module

public import PeriodRoots.Pair
public import PeriodRoots.Images

@[expose] public section

/-!
# A bounded polynomial input on each type of root configuration
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set MvPolynomial SharpPeriods.AlgebraicChart Volumes

variable {d l : ℕ}

def signs (p : Test d l) :=
  let D := SharpLN.Delineation.price (arity 1 d l+1) (regionDegree d l p.totalDegree)
  D+D*(d+1)

def pathBound (d l : ℕ) := tests (order d l) + (l+2+1)

namespace Mask

variable (M : Mask (l+2) d) (p : Test d l)

def coefficients (x : InputSpace (l+2) d) := encode (M.values x)

theorem encoded (i : Fin (arity 1 d l)) : Rep (fun x => M.coefficients x i) (d+1) :=
  M.values_poly _ _

theorem preimage : M.domain p = M.coefficients ⁻¹' Volumes.region p := by
  ext x
  simp only [domain,coefficients,Volumes.region,Set.mem_preimage,decode_encode,generic]

theorem budget : SharpLN.FiberDescent.SignBudget id (M.domain p) (signs p) := by
  rw [preimage]
  exact sign_pull (region_budget p) M.encoded

def mapping (i : Fin (order d l + 1)) : AlgebraicChart.Fraction (slots d l) :=
  ⟨(M.path_poly i).choose,1⟩

theorem map_eq : baseMap M.mapping = path M.list gains := by
  funext x i
  change eval (liftReal x) (M.path_poly i).choose / eval (liftReal x) 1 = _
  rw [map_one,div_one]
  exact (M.path_poly i).choose_spec.2 x

def input : AlgebraicChart.Input (slots d l) (order d l+1) (signs p) (pathBound d l) where
  source := M.domain p
  map := M.mapping
  regular _ _ _ := by simp [mapping,AlgebraicChart.Fraction.regular]
  degrees i := ⟨(M.path_poly i).choose_spec.1.trans (Nat.le_add_left ..),by simp [mapping]⟩
  signs := M.budget p

theorem graph (h : Usable p) :
    ∃ f e, Boxes.Psi _ (Boxes.valueGraph (M.domain p)
      (M.pairing.value (moment M.values M.list))) f e := by
  obtain ⟨f,e,hf⟩ := global_cost (M.input p) (Nat.le_add_right ..)
    (by change MapsTo (baseMap M.mapping) _ _; rw [M.map_eq]; exact M.regular p h) 1 (bound d l)
  refine ⟨f,e,hf _ _ (M.pairing_regular h) ?_⟩
  change (system _).RealSolution _ (baseMap M.mapping) _
  rw [M.map_eq]
  exact M.horizontal p h

end Mask

end SharpPeriods.Roots
