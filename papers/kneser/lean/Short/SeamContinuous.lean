import Short.SeamEstimate
import Short.SeamNorm

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {g : ℂ → ℂ} {y : ℝ}

def extOp (L : ℂ) (g : ℂ → ℂ) (x : ℝ) : ℂ :=
  if x ∈ Ioo (-L.im) L.im then op L g (u L x) else g (u L x) * mass L x

theorem op_const (pt : IsUpperFixed L) (hy : y ∈ Ioo (-L.im) L.im) (c : ℂ) :
    op L (fun _ => c) (u L y) = c * mass L y := by
  rw [← mass_eq pt hy]
  unfold op avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem extOp_cont (pt : IsUpperFixed L) (hg : Continuous g) :
    ContinuousOn (extOp L g) (Icc (-L.im) L.im) := by
  intro y hy
  have hc := (hg.comp (u_cont L))
  by_cases hi : y ∈ Ioo (-L.im) L.im
  · have ho := (op_an pt hc.continuousOn hi).continuousAt.comp
      (f:=u L) (u_cont L).continuousAt
    apply (ho.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
    exact ite_eq_left hx
  let v := g (u L y)
  have hm := mass_cont pt y hy
  have hs : Tendsto (fun x => (g (u L x) - v) * mass L x)
      (𝓝[Icc (-L.im) L.im] y) (𝓝 0) := by
    have hd : ContinuousWithinAt (fun x => (g (u L x) - v) * mass L x)
        (Icc (-L.im) L.im) y :=
      (hc.continuousAt.continuousWithinAt.sub continuousWithinAt_const).mul hm
    simpa [v] using hd.tendsto
  have hd : Tendsto (fun x => extOp L g x - v * mass L x)
      (𝓝[Icc (-L.im) L.im] y) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    have hh := endpoint_estimate pt hg hy (fixed_of_end pt hy hi) (show 0 < ε/2 by positivity)
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, Metric.tendsto_nhds.mp hs ε hp]
      with x hx hl
    by_cases hxi : x ∈ Ioo (-L.im) L.im
    · rw [dist_zero_right, extOp, ite_eq_left hxi, ← op_const pt hxi v,
        ← op_sub (g:=g) (f:=fun _ => v) pt hxi hc.continuousOn continuousOn_const]
      have hb := avg_le (f:=fun t => (g (u L t) - v) * K (u L t) (u L x))
        (A:=ε/2) (B:=ε/2*(5/3)) pt hxi (fun t ht => hx t ht hxi)
      refine hb.trans_lt ?_
      have hr := rate_lt_one pt
      unfold rate at hr
      have hp' : L.im/Real.pi < 1 := (div_lt_one Real.pi_pos).mpr pt.lt_pi
      nlinarith
    · rw [extOp, ite_eq_right hxi, ← sub_mul]
      exact hl
  have he : extOp L g y = v * mass L y := ite_eq_right hi
  unfold ContinuousWithinAt
  rw [he]
  simpa only [sub_add_cancel, zero_add] using hd.add (hm.tendsto.const_mul v)


end Short.Kneser.Seam
