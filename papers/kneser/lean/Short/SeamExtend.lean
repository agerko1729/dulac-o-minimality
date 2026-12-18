import Short.SeamJump
import Short.SeamGeometry
import Short.TilingLocal

/-! Analytic extension across the two edges of the exponential region. -/

noncomputable section
namespace Short.Kneser.Seam
open Set Filter Complex MeasureTheory
open scoped Topology
set_option autoImplicit false

def lineTerm (L : ℂ) (h : ℂ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  h (u L t) * (u L t - w)⁻¹
def arcTerm (L : ℂ) (h : ℂ → ℂ) (w : ℂ) (t : ℝ) : ℂ :=
  h (u L t) * (exp (u L t) / (exp (u L t) - w))
def regular (L : ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ := avg L (arcTerm L h w)

def first (L : ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ := side L h (-1) w + regular L h w
def second (L : ℂ) (h : ℂ → ℂ) (w : ℂ) : ℂ := side L h 1 w + regular L h w - op L h w

/-- Use the interior formula in the open lens and the appropriate
analytic continuation on the exterior of each edge. -/
def extended (L : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z.re ≤ L.re then first L h z
  else if ‖z‖ < ‖L‖ then transform L h z else second L h (log z)

variable {L z w : ℂ} {h : ℂ → ℂ} {t : ℝ}

theorem extended_interior (hz : z ∈ interiorTile L) :
    extended L h z = transform L h z := by
  rw [extended, ite_eq_right hz.1.not_ge, ite_eq_left hz.2]

theorem line_distinct (hz : z.re ≠ L.re) : u L t - z ≠ 0 :=
  sub_ne_zero.mpr fun he ↦ hz ((congrArg re he.symm).trans (u_re L t))

theorem arc_distinct (hL : IsUpperFixed L) (hz : ‖z‖ < ‖L‖) : exp (u L t) - z ≠ 0 := by
  intro he
  have hx := congrArg norm (sub_eq_zero.mp he)
  rw [norm_exp, u_re, ← hL.radius] at hx
  exact hz.ne' hx

variable (hL : IsUpperFixed L)
  (hc : ContinuousOn (fun t ↦ h (u L t)) (Icc (-L.im) L.im))
include hL hc

theorem line_int (hz : z.re ≠ L.re) :
    IntervalIntegrable (lineTerm L h z) volume (-L.im) L.im :=
  (hc.mul (((u_cont L).sub continuous_const).inv₀
    (fun _ ↦ line_distinct hz)).continuousOn).intervalIntegrable_of_Icc (edge_le hL)

theorem arc_int (hn : ∀ s ∈ Icc (-L.im) L.im, exp (u L s) - z ≠ 0) :
    IntervalIntegrable (arcTerm L h z) volume (-L.im) L.im := by
  have he := continuous_exp.comp (u_cont L)
  exact (hc.mul (he.continuousOn.div (he.sub continuous_const).continuousOn hn))
    |>.intervalIntegrable_of_Icc (edge_le hL)

theorem regular_an (hz : ‖z‖ < ‖L‖) : AnalyticAt ℂ (regular L h) z := by
  exact avg_an (Q := fun p ↦ exp p.2 / (exp p.2 - p.1)) hL hc fun _ _ ↦
    analyticAt_snd.cexp'.div (analyticAt_snd.cexp'.sub analyticAt_fst) (arc_distinct hL hz)

theorem transform_an (hz : z ∈ interiorTile L) : AnalyticAt ℂ (transform L h) z :=
  avg_an (Q := fun p ↦ (p.2 - p.1)⁻¹ + exp p.2 / (exp p.2 - p.1)) hL hc fun _ _ ↦
    ((analyticAt_snd.sub analyticAt_fst).inv (line_distinct hz.1.ne')).add
      (analyticAt_snd.cexp'.div (analyticAt_snd.cexp'.sub analyticAt_fst) (arc_distinct hL hz.2))

theorem first_eq (hz : z ∈ interiorTile L) : first L h z = transform L h z := by
  unfold first regular transform
  rw [side_right hL hz.1 hc]
  simp_rw [mul_add]
  change avg L (lineTerm L h z) + avg L (arcTerm L h z) =
    avg L (fun t ↦ lineTerm L h z t + arcTerm L h z t)
  unfold avg
  rw [intervalIntegral.integral_add (line_int hL hc hz.1.ne')
    (arc_int hL hc (fun _ _ ↦ arc_distinct hL hz.2)), mul_add]

theorem second_eq (hz : exp w ∈ interiorTile L) : second L h w = transform L h (exp w) := by
  have hl : w.re < L.re := by simpa [norm_exp,hL.radius] using hz.2
  have ha : IntervalIntegrable (arcTerm L h w) volume (-L.im) L.im := by
    apply arc_int hL hc
    intro t ht
    exact sub_ne_zero.mpr (fun e ↦ (hl.trans_le (exp_u_re_le hL ht)).ne' (congrArg re e))
  have hd := line_int hL hc hl.ne
  have hd' := line_int hL hc hz.1.ne'
  have ha' := arc_int hL hc (z := exp w) (fun _ _ ↦ arc_distinct hL hz.2)
  have he : (fun t ↦ h (u L t) * K (u L t) w) = fun t ↦
      lineTerm L h w t + arcTerm L h w t - (lineTerm L h (exp w) t + arcTerm L h (exp w) t) := by
    funext t
    unfold K lineTerm arcTerm
    rw [H_eq' (sub_ne_zero.mp (arc_distinct (t := t) hL hz.2)),
        show exp w - u L t = -(u L t-exp w) by ring, inv_neg]
    ring
  unfold second regular op transform
  rw [side_left hL hl hc, he]
  simp_rw [mul_add]
  let j := fun t ↦ lineTerm L h w t + arcTerm L h w t
  let k := fun t ↦ lineTerm L h (exp w) t + arcTerm L h (exp w) t
  have hj : IntervalIntegrable j volume (-L.im) L.im := hd.add ha
  have hk : IntervalIntegrable k volume (-L.im) L.im := hd'.add ha'
  change avg L (lineTerm L h w) + avg L (arcTerm L h w) - avg L (fun t ↦ j t - k t) = avg L k
  unfold avg
  rw [intervalIntegral.integral_sub hj hk]
  unfold j
  rw [intervalIntegral.integral_add hd ha]
  ring

theorem first_near (hz : ‖z‖ < ‖L‖) :
    first L h =ᶠ[𝓝 z] extended L h := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
  unfold extended
  split_ifs with hl
  · rfl
  · exact first_eq hL hc ⟨lt_of_not_ge hl,hw⟩

theorem second_near (hz : L.re < z.re) :
    (fun w ↦ second L h (log w)) =ᶠ[𝓝 z] extended L h := by
  filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hz] with w hw
  rw [extended, ite_eq_right hw.not_ge]
  by_cases hr : ‖w‖ < ‖L‖
  · have hn : w ∈ slitPlane := Or.inl (hL.re.pos.trans hw)
    have he := exp_log (slitPlane_ne_zero hn)
    rw [ite_eq_left hr, second_eq hL hc (by rw [he]; exact ⟨hw,hr⟩), he]
  · rw [ite_eq_right hr]

theorem extended_jump (ht : t ∈ Ioo (-L.im) L.im) :
    extended L h (exp (u L t)) - extended L h (u L t) =
      h (u L t) - op L h (u L t) := by
  have hj : ‖u L t‖ < ‖L‖ := hL.radius.symm ▸ (u_mem hL ht).2
  have he : log (exp (u L t)) = u L t :=
    log_exp (by simp only [u_im]; linarith [ht.1,hL.lt_pi]) (by simp only [u_im]; linarith [ht.2,hL.lt_pi])
  have hu := (first_near hL hc hj).self_of_nhds
  have hv := (second_near hL hc (exp_u_re hL ht)).self_of_nhds
  dsimp only at hv
  rw [← hu, ← hv, he]
  unfold first second
  linear_combination side_jump (h := h) ht

theorem extended_an
    (ha : ∀ t ∈ Ioo (-L.im) L.im, AnalyticAt ℂ h (u L t)) :
    AnalyticOnNhd ℂ (extended L h) (initialRegion L) := by
  intro z hz
  rcases lt_or_eq_of_le hz.2.1 with hm | hm
  · rcases eq_or_lt_of_le hz.1 with he | hl
    · have ht := u_Ioo_of hL he.symm hm
      have hs := side_an hL ht hc (ha _ ht) (Or.inr rfl)
      rw [u_im_eq he.symm] at hs
      exact (hs.add (regular_an hL hc hm)).congr (first_near hL hc hm)
    · apply (transform_an hL hc ⟨hl,hm⟩).congr
      filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hm,
        continuousAt_const.eventually_lt continuous_re.continuousAt hl] with w hw hw'
      exact (extended_interior ⟨hw',hw⟩).symm
  have hn : z ∈ slitPlane := Or.inl (hL.re.pos.trans_le hz.1)
  have hE := exp_log (slitPlane_ne_zero hn)
  obtain ⟨hh,he⟩ := hL.log_edge hz hm
  have hr : ‖log z‖ < ‖L‖ := hL.radius.symm ▸ hh.2
  have ht := u_Ioo_of hL he hr
  have hl : L.re < z.re := by simpa [u_im_eq he,hE] using exp_u_re hL ht
  have hs := side_an hL ht hc (ha _ ht) (Or.inl rfl)
  have hop := op_an hL hc ht
  rw [u_im_eq he] at hs hop
  have hb : AnalyticAt ℂ (second L h) (log z) :=
    (hs.add (regular_an hL hc hr)).sub hop
  exact (hb.comp (analyticAt_id.clog hn)).congr (second_near hL hc hl)

end Short.Kneser.Seam
