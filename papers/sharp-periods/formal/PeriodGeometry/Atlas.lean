module

public import PeriodGeometry.Patch

@[expose] public section

/-!
# Rational horizontal graphs from a finite logarithmic atlas

The regular lifts need only be dense on the real parameter set.
Take the union of projected patch graphs, close it, and restrict
back to the parameter set.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN SharpLN.LN SharpLN.Formula SharpPeriods.Boxes

namespace SharpPeriods.Horizontal

variable {k r j v b N F D : ℕ} {B : Ordinary j r}
  {U : Set (RealSpace k)} {φ : RealSpace k → Space j} {X : RealSpace k → Vector r}

/-- The cover and all costs are independent of the choice of
solution and of the rational pairing. -/
structure Atlas (B : Ordinary j r) (U : Set (RealSpace k)) (φ : RealSpace k → Space j) (N : ℕ) where
  patch : Fin N → Patch B U φ
  dense : U ⊆ closure (⋃ i, (patch i).source)

namespace Atlas

variable (A : Atlas B U φ N) (Q : Pairing k r v b)

def regularFormat (v : ℕ) := max ((v+v)+k) (Finset.univ.sup fun i => (A.patch i).format v)

def regularDegree (b : ℕ) := ∑ i, (A.patch i).degree b

def format (v F : ℕ) := max (A.regularFormat v + ((v+v)+k)+2) (F+(v+v))

def degree (b D : ℕ) := A.regularDegree b + 7 + D

/-- Full graph of all real and imaginary parts, with the value
coordinates first. -/
theorem graph_cost (Y : B.RealSolution U φ X) (hQ : Q.regular U) (hu : Psi k U F D) :
    Psi ((v+v)+k) (valueGraph U (Q.value X)) (A.format v F) (A.degree b D) := by
  let g := Q.value X
  let T := fun i => valueGraph (A.patch i).source g
  let S := ⋃ i ∈ (Finset.univ : Finset (Fin N)), T i
  have hX a : ContinuousOn (fun x => X x a) U :=
    fun x hx => (Y.section_diff x hx a).continuousAt.continuousWithinAt
  have hs : S ⊆ valueGraph U g := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact ⟨(A.patch i).source_sub hi.1,hi.2⟩
  have hd : U ⊆ closure (back (Nat.le_add_left k (v+v)) '' S) := by
    refine A.dense.trans (closure_mono ?_)
    rintro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨Fin.append (g x) x,?_,back_app _ _⟩
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,(mem_valueGraph _ _).mpr ⟨hi,rfl⟩⟩
  have hc : Psi ((v+v)+k) S (A.regularFormat v) (A.regularDegree b) := by
    refine union_cost Finset.univ T _ (le_max_left _ _) fun i hi => ?_
    exact ((A.patch i).graph_cost Q Y hQ).enlarge
      ((Finset.le_sup (f := fun j => (A.patch j).format v) hi).trans (le_max_right _ _)) le_rfl
  exact dense_graph_cost (Q.value_continuous hQ hX) hs hd hc hu

theorem sign_cost (Y : B.RealSolution U φ X) (hQ : Q.regular U)
    (hu : FiberDescent.SignBudget id U D) :
    Psi ((v+v)+k) (valueGraph U (Q.value X)) (A.format v (k+1)) (A.degree b ((D+2)^cadExponent k)) :=
  A.graph_cost Q Y hQ (Boxes.sign_cost hu)

theorem solution_cost (Y : B.RealSolution U φ X) (hu : Psi k U F D) :
    Psi ((r+r)+k) (valueGraph U (fun x => Grid.split (X x))) (A.format r F) (A.degree 0 D) := by
  simpa only [Pairing.identity_value] using A.graph_cost (Pairing.identity k r) Y (Pairing.identity_regular U) hu

end Atlas

end SharpPeriods.Horizontal