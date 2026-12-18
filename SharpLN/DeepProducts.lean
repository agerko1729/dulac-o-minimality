module

public import SharpLN.DeepStrip
public import SharpLN.LocalProducts
public import SharpLN.WallProducts
public import SharpLN.GradientPolynomial
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Monomial approximation in one deep Euler coordinate

Freeze all other coordinates in the enlarged product. The
slope is uniform in their values, by connectedness. The
error does not depend on the length of the annulus.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

open Set Metric Complex DeepLog

variable {ι : Type*} (A : Product ι) {R : ℝ}

private theorem axis_connected {r R : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hR : 1 < R) :
    IsConnected {z : ℂ | ‖z‖ < R ∧ r < R * ‖z‖} := by
  let S := {t : ℝ | Real.exp t < R ∧ r < R * Real.exp t}
  have hc : S.OrdConnected := by
    constructor
    intro x hx y hy t ht
    exact ⟨(Real.exp_le_exp.mpr ht.2).trans_lt hy.1, hx.2.trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.1) (by linarith))⟩
  have hz : 0 ∈ S := by simp [S, hR, hr'.trans_lt hR]
  have he : {z : ℂ | ‖z‖ < R ∧ r < R * ‖z‖} = Complex.exp '' (reCLM ⁻¹' S) := by
    ext z
    constructor
    · intro h
      have hn : z ≠ 0 := by intro e; simp [e] at h; linarith
      refine ⟨Complex.log z, ?_, Complex.exp_log hn⟩
      simpa [S, Complex.log_re, Real.exp_log (norm_pos_iff.mpr hn)] using h
    · rintro ⟨u, hu, rfl⟩
      simpa [Complex.norm_exp, S] using hu
  rw [he]
  have hv : Convex ℝ S := hc.convex
  exact ((hv.linear_preimage reCLM.toLinearMap).isConnected ⟨0, hz⟩).image _ continuous_exp.continuousOn

theorem Product.connected (hR : 1 < R) : IsConnected (A.P R) := by
  let S := fun i => {z : ℂ | ‖z‖ < R ∧ (i ∈ A.euler → A.inner i < R * ‖z‖)}
  have he : A.P R = univ.pi S := by
    ext x; simp [S, Product.P, forall_and]
  rw [he, isConnected_univ_pi]
  intro i
  by_cases hi : i ∈ A.euler
  · simpa [S, hi] using axis_connected (A.nonneg _ hi) (A.le_one _ hi) hR
  · have hd : S i = ball 0 R := by ext; simp [S, hi, mem_ball]
    rw [hd]
    exact (convex_ball (0 : ℂ) R).isConnected ⟨0, mem_ball_self (by linarith)⟩

namespace Deep

variable [Fintype ι] [DecidableEq ι] {A} {l : ℝ} {k B : ℕ}
  (G : Chain A l k B) (H : Poly ι k) {i : ι} {e : Walls.Edge}

def move (i : ι) (z : ι → ℂ) (w : ℂ) := Function.update z i (Complex.exp (-w))

def test (i : ι) (z : ι → ℂ) := onGraph H G.val ∘ move i z

omit [Fintype ι] in
theorem inside (hR : 1 < R) (he : A.inner i = e.inner) {z : ι → ℂ}
    (hz : z ∈ A.P R) {w : ℂ} (hw : w ∈ strip e) : move i z w ∈ A.P R := by
  have h : -Real.log ‖Complex.exp (-w)‖ ∈ e.range := by
    rw [Complex.norm_exp, Real.log_exp, neg_re, neg_neg]
    cases e with
    | ray => exact le_of_lt hw
    | segment L hp =>
      change 0 < min w.re (L - w.re) at hw
      exact ⟨(lt_min_iff.mp hw).1.le, le_of_lt (sub_pos.mp (lt_min_iff.mp hw).2)⟩
  obtain ⟨ht, hb⟩ := (e.log_closed (Complex.exp_ne_zero _)).mp h
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; simpa [move] using ht.trans_lt hR
    · simpa [move, Function.update_of_ne hj] using hz.1 j
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [he, move, Function.update_self]
      exact hb.trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hR)
    · simpa [move, Function.update_of_ne hji] using hz.2 j hj

theorem deriv_test (hi : i ∈ A.euler) {z : ι → ℂ} {w : ℂ} (hw : move i z w ∈ A.P l) :
    HasDerivAt (test G H i z) (-onGraph (G.derive i H) G.val (move i z w)) w := by
  let y := move i z w
  have hy : y i = Complex.exp (-w) := Function.update_self _ _ _
  have ht := (coordinate_diff (G.onGraph_diff H hw) i).hasDerivAt
  change HasDerivAt (fun t => onGraph H G.val (Function.update y i t))
    (partialD (onGraph H G.val) y i) (y i) at ht
  rw [hy] at ht
  have hd := ht.comp w (hasDerivAt_neg w).cexp
  rw [← G.derive_eq _ _ hw]
  change HasDerivAt _ (-(A.frame y i * partialD (onGraph H G.val) y i)) _
  rw [Product.frame, ite_eq_left hi, hy]
  simpa only [test, Function.comp_def, move, y, Function.update_idem, mul_neg,
    mul_one, neg_mul, mul_comm] using hd

theorem rate (hi : i ∈ A.euler) {z : ι → ℂ} {w : ℂ} (hw : move i z w ∈ A.P l) :
    logRate (test G H i z) w =
      -(onGraph (G.derive i H) G.val (move i z w) / onGraph H G.val (move i z w)) := by
  rw [logRate, (deriv_test G H hi hw).deriv, neg_div]
  rfl

theorem periodic (i : ι) (z : ι → ℂ) : Function.Periodic (test G H i z) period := by
  intro w
  have he : Complex.exp (-(w + period)) = Complex.exp (-w) := by
    rw [Complex.exp_neg, period, Complex.exp_periodic, Complex.exp_neg]
  simp only [test, Function.comp_apply, move, he]

variable {M D : ℝ} (hi : i ∈ A.euler) (he : A.inner i = e.inner)
  (hR : 1 < R) (hl : R < l) (hn : ∀ z ∈ A.P R, onGraph H G.val z ≠ 0)
  (hb : ∀ z ∈ A.P R, ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖ ≤ M)

def family : Family (A.P R) e M where
  P := test G H i
  diff _ hz _ hw := (deriv_test G H hi (A.K_subset_P hl
    (A.P_subset_K _ (inside hR he hz hw)))).differentiableAt
  nonzero _ hz _ hw := hn _ (inside hR he hz hw)
  periodic z _ := periodic G H i z
  bound z hz w hw := by
    have ha := inside hR he hz hw
    have h := A.K_subset_P hl (A.P_subset_K _ ha)
    rw [rate G H hi h, norm_neg, ← G.derive_eq _ _ h]
    exact hb _ ha
  continuous := by
    let T := fun x : (ι → ℂ) × ℂ => move i x.1 x.2
    have ht : Continuous T := continuous_fst.update i (continuous_exp.comp continuous_snd.neg)
    have hs (x : (ι → ℂ) × ℂ) (hx : x ∈ A.P R ×ˢ strip e) : T x ∈ A.P R :=
      inside hR he hx.1 hx.2
    have ht' (x) (hx : x ∈ A.P R ×ˢ strip e) : T x ∈ A.P l := A.K_subset_P hl (A.P_subset_K _ (hs x hx))
    have hd (p : Poly ι k) : ContinuousOn (onGraph p G.val ∘ T) (A.P R ×ˢ strip e) :=
      fun x hx => ((G.onGraph_diff p (ht' x hx)).continuousAt.comp ht.continuousAt).continuousWithinAt
    exact ((hd (G.derive i H)).div (hd H) (fun x hx => hn _ (hs x hx))).neg.congr
      (fun x hx => rate G H hi (ht' x hx))

include hi he hR hl hn hb in
/-- All deep values in one coordinate share an integer slope.
The additive offset may still depend on the frozen coordinates. -/
theorem to_center (hD : 64 < D) (hM : 0 ≤ M) (hsmall : 512 * M / D ^ 2 < 1 / 2) :
    ∃ m : ℤ, |(m : ℝ)| ≤ M ∧
      ∀ z ∈ A.P R, ∀ w : ℂ, w ≠ 0 → D ≤ depth e (-Real.log ‖w‖) →
        |Real.log ‖onGraph H G.val (Function.update z i w)‖ + m * Real.log ‖w‖ -
          defect (test G H i z) m (center e D)| ≤ 1024 * M / D := by
  let F := family G H hi he hR hl hn hb
  obtain ⟨m, hm⟩ := F.exponent (A.connected hR) hD hM hsmall
  refine ⟨m, hm.1, ?_⟩
  intro z hz w hw ht
  let v := -Complex.log w
  have hv : v ∈ core e D := by simpa [v, core, Complex.log_re] using ht
  have hh : |v.im| ≤ 8 := by
    rw [show v.im = -(Complex.log w).im from rfl, abs_neg, abs_le]
    exact ⟨by linarith [neg_pi_lt_log_im w, Real.pi_lt_four], by linarith [log_im_le_pi w, Real.pi_lt_four]⟩
  have he' : defect (F.P z) m v =
      Real.log ‖onGraph H G.val (Function.update z i w)‖ + m * Real.log ‖w‖ := by
    simp [defect, F, family, test, move, v, Complex.log_re, Complex.exp_log hw]
  have hh' := hm.to_center hz (by linarith) hv hh
  rwa [he'] at hh'

end Deep

end

end SharpLN.Annular
