module

public import SharpLN.OrdinaryTravel
public import SharpLN.OrdinaryRadius
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# The smooth endpoint map on a real box

The fiber component of the endpoint is computed by a convergent
Lie series. The derivative in the initial fiber variable differs
from the identity by at most the prescribed tolerance.
-/

namespace SharpLN.Ordinary.LocalGraph

open MvPolynomial AnnularRecursion
open scoped ContDiff

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

def endpoint (z : I ⊕ J → ℝ) (k : J) :=
  flow (H.speed (boxSize B T)) (X (.inl (.inr k))) (travel a (boxSize B T) z)

def box (a : I → ℝ) (B T : ℕ) : Set (I ⊕ J → ℝ) :=
  {z | (∀ j, |a j - z (.inl j)| ≤ boxSize B T) ∧ ∀ k, |z (.inr k)| ≤ B}

include H in
theorem travel_bound {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) :
    ‖travel a (boxSize B T) z‖ < B+2 := by
  have hs := boxSize_pos H.size T
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast H.size
  have hm : boxSize B T ≤ 1 := by
    refine le_trans (boxSize_le H.size T) ?_
    exact div_le_self zero_le_one (by linarith)
  refine lt_of_le_of_lt (b := (B : ℝ)) ?_ (by linarith)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ((j | k) | j)
  · rw [travel_inl, Real.norm_eq_abs]
    have h := abs_sub_abs_le_abs_sub (z (.inl j)) (a j)
    rw [abs_sub_comm] at h
    linarith [hz.1 j, H.center j]
  · simpa only [travel_inl, Real.norm_eq_abs] using hz.2 k
  · rw [travel_inr, Real.norm_eq_abs, abs_div, abs_of_pos hs]
    exact le_trans ((div_le_one hs).mpr (hz.1 j)) (by linarith)

theorem converges (u : Extended I J) :
    Converges (lie (H.speed (boxSize B T)) (X u)) (B+2) :=
  lie_converges _ _ (H.speed_degree _) (by simp) (H.coefficient_nonneg T)
    (H.speed_norm (boxSize_pos H.size T).le)
    (by linarith [Nat.cast_nonneg (α := ℝ) B]) ((H.speed_scale T).1.trans_lt (by norm_num))

theorem endpoint_smooth {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) :
    ContDiffAt ℝ ∞ (H.endpoint T) z := by
  refine contDiffAt_pi.mpr fun k => ?_
  exact ((H.converges T (.inl (.inr k))).contDiffAt
    (by linarith [Nat.cast_nonneg (α := ℝ) B]) (H.travel_bound T hz)).comp z
      (travel_smooth a _).contDiffAt

theorem endpoint_deriv {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) (v : I ⊕ J → ℝ) (k : J) :
    fderiv ℝ (H.endpoint T) z v k =
      fderiv ℝ (flow (H.speed (boxSize B T)) (X (.inl (.inr k))))
        (travel a (boxSize B T) z) (travelD (boxSize B T) v) := by
  have he := DFunLike.congr_fun (fderiv_apply ((H.endpoint_smooth T hz).differentiableAt
    (by simp)) k) v
  have hd := ((H.converges T (.inl (.inr k))).hasFDerivAt
    (by linarith [Nat.cast_nonneg (α := ℝ) B]) (H.travel_bound T hz)).differentiableAt.hasFDerivAt
  exact he.symm.trans (DFunLike.congr_fun (hd.comp z (travel_deriv a _ z)).fderiv v)

theorem endpoint_error {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) (w : J → ℝ) :
    ‖fderiv ℝ (H.endpoint T) z (vertical w) - w‖ ≤ 1 / (T+1 : ℝ) * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [Pi.sub_apply, H.endpoint_deriv T hz]
  let s := boxSize B T
  let p : MvPolynomial (Extended I J) ℝ := X (.inl (.inr k))
  let L := fderiv ℝ (flow (H.speed s) p) (travel a s z) - gradient p (travel a s z)
  have hL : ‖L‖ ≤ 1 / (T+1 : ℝ) := by
    have h := flow_error (H.speed s) p (H.speed_degree _) (by simp [p])
      (H.coefficient_nonneg T) (H.speed_norm (boxSize_pos H.size T).le)
      (by linarith [Nat.cast_nonneg (α := ℝ) B]) (H.speed_scale T).1 (H.travel_bound T hz)
    simp only [p, realNorm_X, mul_one] at h
    exact h.trans (H.speed_scale T).2
  have h := (L.le_opNorm (travelD s (vertical w))).trans
    (mul_le_mul hL (travelD_vertical _ _) (norm_nonneg _) (by positivity))
  simp only [L, sub_apply, p, gradient_X] at h
  exact h

end
end SharpLN.Ordinary.LocalGraph
