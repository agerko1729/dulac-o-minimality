module

public import SharpLN.OrdinaryFields
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Substituting the return velocity

The endpoint series uses an independent scaled velocity. To return
from a given base point to the center, substitute an affine map
of the ambient variables.
-/

namespace SharpLN.Ordinary

open MvPolynomial
open scoped ContDiff

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [Fintype J]

def travelD (s : ℝ) : (I ⊕ J → ℝ) →L[ℝ] (Extended I J → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim ContinuousLinearMap.proj
    (fun i => (-s⁻¹) • ContinuousLinearMap.proj (.inl i)))

def travel (a : I → ℝ) (s : ℝ) (z : I ⊕ J → ℝ) :=
  travelD s z + Sum.elim (0 : I ⊕ J → ℝ) (fun i => a i / s)

omit [Fintype I] [Fintype J] in
@[simp] theorem travel_inl (a : I → ℝ) (s : ℝ) (z : I ⊕ J → ℝ) (j : I ⊕ J) :
    travel a s z (.inl j) = z j := by simp [travel, travelD]

omit [Fintype I] [Fintype J] in
@[simp] theorem travel_inr (a : I → ℝ) (s : ℝ) (z : I ⊕ J → ℝ) (i : I) :
    travel a s z (.inr i) = (a i - z (.inl i)) / s := by
  simp [travel, travelD, div_eq_mul_inv]
  ring

theorem travel_deriv (a : I → ℝ) (s : ℝ) (z : I ⊕ J → ℝ) :
    HasFDerivAt (travel a s) (travelD s) z :=
  (travelD s).hasFDerivAt.add_const _

theorem travel_smooth (a : I → ℝ) (s : ℝ) : ContDiff ℝ ∞ (travel (J := J) a s) :=
  (travelD (I := I) (J := J) s).contDiff.add contDiff_const

def vertical (w : J → ℝ) : I ⊕ J → ℝ := Sum.elim 0 w

theorem travelD_vertical (s : ℝ) (w : J → ℝ) :
    ‖travelD (I := I) s (vertical w)‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
  rintro ((j | j) | j)
  · simp [travelD, vertical]
  · exact norm_le_pi_norm w j
  · simp [travelD, vertical]

variable [DecidableEq I] {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B)

def LocalGraph.horizontal (z : I ⊕ J → ℝ) (j : I) : I ⊕ J → ℝ :=
  Sum.elim (Pi.single j 1) (fun k => MvPolynomial.eval z (H.rule j k))

def LocalGraph.contact (z v : I ⊕ J → ℝ) (k : J) :=
  v (.inr k) - ∑ j, v (.inl j) * MvPolynomial.eval z (H.rule j k)

theorem LocalGraph.decompose (z v : I ⊕ J → ℝ) :
    v = (∑ j, v (.inl j) • H.horizontal z j) + vertical (H.contact z v) := by
  funext i
  cases i with
  | inl i => simp [horizontal, vertical, Finset.sum_apply, Pi.single_apply, mul_ite]
  | inr i => simp [horizontal, vertical, contact, Finset.sum_apply]

end
end SharpLN.Ordinary
