module

public import PeriodConnection.Weighted
public import PeriodFlat.Data
public import PeriodVolumes.Coordinates

@[expose] public section

/-!
# The moment equations in real coordinates

Use the public coefficient ordering of the volume family.
Number the bounded moments as well. Reordering commutes
with differentiation and with the matrix action.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Volumes


namespace Volume

variable {m d l : ℕ}

abbrev Space (m d l : ℕ) := Point (arity m d l)
abbrev rank (m d l : ℕ) := Fintype.card (States m d (l+2))
abbrev J (m d l : ℕ) := Fin (rank m d l)

def number (m d l : ℕ) : States m d (l+2) ≃ J m d l := Fintype.equivFin _

def moments (x : Space m d l) (i : J m d l) := vector (decode x) ((number m d l).symm i)

def reading (m d l : ℕ) : Space m d l →L[ℝ] Arrangement m d l :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (index m d l (i,a))

theorem reading_eval (x : Space m d l) : reading m d l x = decode x := rfl

theorem reading_dir (j : Fin (arity m d l)) :
    reading m d l (Pi.single j 1) = direction ((index m d l).symm j) := by
  funext i a
  simp only [reading_eval, decode, Pi.single_apply, direction_eval,
    Equiv.eq_symm_apply]

abbrev Raw (m d l : ℕ) := Table m d (l+2)

def ordered (A : Raw m d l) (a : Fin (arity m d l)) (i k : J m d l) :=
  A ((index m d l).symm a) ((number m d l).symm i) ((number m d l).symm k)

variable {T : Pivot m d (l+2)} {A : Raw m d l} (h : System T A) {x : Space m d l}
  (hx : decode x ∈ T.regular) (hb : Transport.Boundary (decode x))

include h hx hb

theorem deriv_moment (i : J m d l) :
    HasFDerivAt (fun z => moments z i)
      (((ContinuousLinearMap.proj ((number m d l).symm i)).comp
        (fderiv ℝ vector (decode x))).comp (reading m d l)) x := by
  let L : (States m d (l+2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ((number m d l).symm i)
  exact (L.hasFDerivAt.comp _ (h.diff _ hx hb).hasFDerivAt).comp x (reading m d l).hasFDerivAt

theorem dv_moment (j : Fin (arity m d l)) (i : J m d l) :
    dv j moments x i = ∑ k, eval (T.lift (decode x)) (ordered A j i k) * moments x k := by
  unfold dv Transport.dir
  rw [(deriv_moment h hx hb i).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, reading_dir]
  rw [h.ode _ hx hb]
  have he (a b : Slot m d (l+2)) : flatten (direction a) b = if b = a then 1 else 0 :=
    extract_units _ _
  simp only [he, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', mem_univ, ite_true]
  change (∑ k, eval _ (A _ _ k) * vector (decode x) k) = _
  symm
  exact (number m d l).symm.sum_comp (fun k =>
    eval (T.lift (decode x)) (A ((index m d l).symm j) ((number m d l).symm i) k) *
      vector (decode x) k)

end Volume

end SharpPeriods.Flat
