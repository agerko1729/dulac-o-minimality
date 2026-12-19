import KneserContraction
import KneserLogSlope
import Short.TilingGeometry

/-!
# The normalized Koenigs linearization

Summing the logarithms of the divided differences along the orbit gives
a single-valued logarithm of the nonvanishing factor in the linearization.
The resulting function equals the classical rescaled limit, so also
characterizes every normalized solution of the Schröder equation.
-/

noncomputable section
open Set Complex Filter Function
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

def correction (L z : ℂ) := ∑' n, turn L (log^[n] z)

def koenigs (L z : ℂ) := (z-L) * exp (correction L z)

variable {L z : ℂ} (pt : IsUpperFixed L)
include pt

lemma attracting : Attraction L log := by
  refine ⟨pt.pos,pt.log_fixed_end,log_analytic,log_upper,?_⟩
  intro h
  obtain ⟨w,_,he⟩ := h (show (⟨0,Real.pi+1⟩ : ℂ) ∈ upper from (show 0 < Real.pi+1 by positivity))
  have hh := log_im_le_pi w
  rw [he] at hh
  change Real.pi+1 ≤ Real.pi at hh
  linarith

lemma correction_data : (∀ z ∈ upper, Summable (fun n => turn L (log^[n] z))) ∧
    AnalyticOnNhd ℂ (correction L) upper :=
  orbit_sum (attracting pt) (turn_analytic pt.pos) (turn_zero pt.pos pt.log_fixed_end)

lemma correction_zero : correction L L = 0 := by
  have he (n : ℕ) : log^[n] L = L := iterate_fixed pt.log_fixed_end n
  simp only [correction,he,turn_zero pt.pos pt.log_fixed_end,tsum_zero]

lemma correction_step (hz : z ∈ upper) : correction L z = turn L z + correction L (log z) := by
  unfold correction
  rw [((correction_data pt).1 z hz).tsum_eq_zero_add]
  rfl

theorem koenigs_linearizes : Linearizes L (koenigs L) := by
  have h := (correction_data pt).2
  refine ⟨(analyticOnNhd_id.sub analyticOnNhd_const).mul h.cexp,by simp [koenigs],?_,?_⟩
  · have he := ((hasDerivAt_id' L).sub_const L).mul (h L pt.pos).differentiableAt.hasDerivAt.cexp
    simp only [correction_zero pt,exp_zero,one_mul,sub_self,zero_mul,add_zero] at he
    exact he
  · intro w hw
    have he : (w-L) * dslope log L w = log w - L := by
      simpa only [smul_eq_mul,pt.log_fixed_end] using sub_smul_dslope log L w
    have hn : dslope log L w ≠ 0 := fun e => by
      have hh := slope_negative pt.pos hw
      simp [e] at hh
    rw [koenigs,koenigs,correction_step pt hw,turn,exp_add,exp_add,pt.fixed,exp_log hn,← he]
    ring

omit pt in
lemma Linearizes.iterate {χ : ℂ → ℂ} (h : Linearizes L χ) (hz : z ∈ upper) (n : ℕ) :
    L^n * χ (log^[n] z) = χ z := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',pow_succ,mul_assoc,h.equation _ (log_upper.iterate n hz),ih]

theorem koenigs_limit (hz : z ∈ upper) :
    Tendsto (fun n => L^n * (log^[n] z - L)) atTop (𝓝 (koenigs L z)) := by
  have he (n : ℕ) : L^n * (log^[n] z - L) = koenigs L z / exp (correction L (log^[n] z)) := by
    rw [eq_div_iff (exp_ne_zero _),mul_assoc]
    exact (koenigs_linearizes pt).iterate hz n
  have h := (correction_data pt).2 L pt.pos
  have hh := h.continuousAt.tendsto.comp (iterates_tendsto (attracting pt) hz)
  have hc := (tendsto_const_nhds (x := koenigs L z)).div (continuous_exp.tendsto _ |>.comp hh)
    (exp_ne_zero _)
  simp only [correction_zero pt,exp_zero,div_one] at hc
  exact hc.congr' (Eventually.of_forall fun n => (he n).symm)

theorem Linearizes.unique {χ : ℂ → ℂ} (h : Linearizes L χ) : EqOn χ (koenigs L) upper := by
  intro z hz
  have hc := continuousAt_dslope_same.mpr h.normalized.differentiableAt
  have he (n : ℕ) : L^n * (log^[n] z - L) * dslope χ L (log^[n] z) = χ z := by
    have q := sub_smul_dslope χ L (log^[n] z)
    rw [smul_eq_mul,h.zero,sub_zero] at q
    rw [mul_assoc,q,h.iterate hz n]
  have hh := (koenigs_limit pt hz).mul (hc.tendsto.comp (iterates_tendsto (attracting pt) hz))
  simp only [dslope_same,h.normalized.deriv,mul_one,Function.comp_apply,he] at hh
  exact tendsto_nhds_unique tendsto_const_nhds hh

omit pt in
lemma log_inj_upper : InjOn log upper := by
  intro u hu v hv he
  simpa only [exp_log (upper_ne hu),exp_log (upper_ne hv)] using congrArg exp he

theorem Linearizes.injective {χ : ℂ → ℂ} (h : Linearizes L χ) : InjOn χ upper := by
  intro u hu v hv he
  have heq (n : ℕ) : χ (log^[n] u) = χ (log^[n] v) := by
    apply mul_left_cancel₀ (pow_ne_zero n (upper_ne pt.pos))
    rw [h.iterate hu n,h.iterate hv n,he]
  have hs := (h.analytic L pt.pos).hasStrictDerivAt
  have hne : deriv χ L ≠ 0 := by rw [h.normalized.deriv]; exact one_ne_zero
  have ht := hs.eventually_left_inverse hne
  obtain ⟨n,hu',hv'⟩ := ((iterates_tendsto (attracting pt) hu).eventually ht |>.and
    ((iterates_tendsto (attracting pt) hv).eventually ht)).exists
  have hn : log^[n] u = log^[n] v := by rw [← hu',heq, hv']
  exact log_inj_upper.iterate log_upper n hu hv hn

end Short.Kneser.History
