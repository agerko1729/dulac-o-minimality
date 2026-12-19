import KneserUpper
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Iteration towards an interior fixed point

A non-surjective holomorphic self-map fixing an interior point contracts
radially on each smaller concentric disk. Hence the orbit sum of a
holomorphic function vanishing at that point converges locally uniformly.
-/

noncomputable section
open Set Complex Metric Filter Function
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {a z : ℂ} {f : ℂ → ℂ}

private lemma max_slope (hd : DifferentiableOn ℂ f (ball 0 1)) (h0 : f 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ w ∈ ball (0 : ℂ) 1, ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ ‖dslope f 0 w‖ * ‖z‖ := by
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr'
  have hc := ((differentiableOn_dslope (ball_mem_nhds 0 zero_lt_one)).mpr hd).continuousOn
  obtain ⟨w,hw,h⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr⟩ (hc.mono hs).norm
  refine ⟨w,hs hw,fun z hz => ?_⟩
  have e : f z = dslope f 0 z * z := by
    simpa [h0,mul_comm] using (sub_smul_dslope f 0 z).symm
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_right (h (mem_closedBall_zero_iff.mpr hz)) (norm_nonneg _)

structure Attraction (a : ℂ) (f : ℂ → ℂ) : Prop where
  mem : a ∈ upper
  fixed : f a = a
  analytic : AnalyticOnNhd ℂ f upper
  maps : MapsTo f upper upper
  proper : ¬ SurjOn f upper upper

variable (h : Attraction a f)
include h

private lemma slope_lt {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : ‖dslope (onDisk f a) 0 w‖ < 1 := by
  obtain ⟨hd,hm,h0⟩ := onDisk_data h.analytic h.maps h.mem
  have hm' : MapsTo (onDisk f a) (ball 0 1) (closedBall (onDisk f a 0) 1) := by rwa [h0]
  have hb := norm_dslope_le_div_of_mapsTo_ball hd hm' hw
  rw [div_one] at hb
  apply lt_of_le_of_ne hb
  intro he
  have eq := affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hm' hw (by simpa using he)
  let b := dslope (onDisk f a) 0 w
  have hn : b ≠ 0 := norm_pos_iff.mp (by change 0 < ‖dslope (onDisk f a) 0 w‖; rw [he]; exact zero_lt_one)
  apply h.proper
  intro u hu
  let v := diskMap a u / b
  have hv : ‖v‖ < 1 := by simpa only [v,norm_div,b,he,div_one] using diskMap_lt h.mem hu
  have hx := planeMap_mem h.mem hv
  have ee : diskMap a (f (planeMap a v)) = diskMap a u := by
    have ee := eq (mem_ball_zero_iff.mpr hv)
    change onDisk f a v = onDisk f a 0 + (v-0) * b at ee
    rw [h0,zero_add,sub_zero,show v * b = diskMap a u from div_mul_cancel₀ _ hn] at ee
    simpa only [onDisk,h.fixed] using ee
  exact ⟨planeMap a v,hx,by rw [← plane_disk h.mem (h.maps hx),ee,plane_disk h.mem hu]⟩

lemma contractions {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ k ∈ Ico (0:ℝ) 1, ∀ z ∈ upper, ‖diskMap a z‖ ≤ r → ∀ n : ℕ,
      ‖diskMap a (f^[n] z)‖ ≤ k^n*r := by
  obtain ⟨hd,_,h0⟩ := onDisk_data h.analytic h.maps h.mem
  obtain ⟨w,hw,he⟩ := max_slope hd h0 hr hr'
  let k := ‖dslope (onDisk f a) 0 w‖
  have hk : k ∈ Ico (0:ℝ) 1 := ⟨norm_nonneg _,slope_lt h hw⟩
  refine ⟨k,hk,fun z hz hzr n => ?_⟩
  induction n with
  | zero => simpa
  | succ n ih =>
    have hi := h.maps.iterate n hz
    have hb := ih.trans (mul_le_of_le_one_left hr (pow_le_one₀ hk.1 hk.2.le))
    have hh := he _ hb
    rw [onDisk,h.fixed,plane_disk h.mem hi] at hh
    rw [iterate_succ_apply',pow_succ',mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ih hk.1)

lemma iterates_tendsto (hz : z ∈ upper) : Tendsto (fun n => f^[n] z) atTop (𝓝 a) := by
  obtain ⟨k,hk,he⟩ := contractions h (norm_nonneg _) (diskMap_lt h.mem hz)
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.1 hk.2).mul_const ‖diskMap a z‖
  rw [zero_mul] at h0
  have hh := squeeze_zero_norm (he z hz le_rfl) h0
  have ht := (plane_diff a (z := 0) (by simp)).continuousAt.tendsto.comp hh
  have e (n : ℕ) := plane_disk h.mem (h.maps.iterate n hz)
  simpa only [Function.comp_def,e,show planeMap a 0 = a by simp [planeMap]] using ht

lemma orbit_sum {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g upper) (h0 : g a = 0) :
    (∀ z ∈ upper, Summable (fun n => g (f^[n] z))) ∧
    AnalyticOnNhd ℂ (fun z => ∑' n, g (f^[n] z)) upper := by
  have H (z : ℂ) (hz : z ∈ upper) : Summable (fun n => g (f^[n] z)) ∧
      AnalyticAt ℂ (fun w => ∑' n, g (f^[n] w)) z := by
    obtain ⟨r,hzr,hr⟩ := exists_between (diskMap_lt h.mem hz)
    have hr0 := (norm_nonneg _).trans hzr.le
    obtain ⟨k,hk,he⟩ := contractions h hr0 hr
    let u := g ∘ planeMap a
    have hu : DifferentiableOn ℂ u (ball 0 1) := by
      intro w hw
      have hw' := mem_ball_zero_iff.mp hw
      exact ((hg _ (planeMap_mem h.mem hw')).differentiableAt.comp w (plane_diff a hw')).differentiableWithinAt
    obtain ⟨v,_,hv⟩ := max_slope hu (by simp [u,planeMap,h0]) hr0 hr
    let C := ‖dslope u 0 v‖
    let S := upper ∩ {w | ‖diskMap a w‖ < r}
    have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun w hw =>
      inter_mem (open_upper.mem_nhds hw.1)
        ((disk_diff h.mem hw.1).continuousAt.norm.eventually_lt continuousAt_const hw.2)
    have hs : z ∈ S := ⟨hz,hzr⟩
    have hsum : Summable (fun n => C * (k^n*r)) :=
      ((summable_geometric_of_lt_one hk.1 hk.2).mul_right r).mul_left C
    have hbound (n : ℕ) (w : ℂ) (hw : w ∈ S) : ‖g (f^[n] w)‖ ≤ C * (k^n*r) := by
      have hb := he w hw.1 hw.2.le n
      have hn := hb.trans (mul_le_of_le_one_left hr0 (pow_le_one₀ hk.1 hk.2.le))
      have hh := hv _ hn
      rw [show u (diskMap a (f^[n] w)) = g (f^[n] w) by
        simp only [u,comp_apply,plane_disk h.mem (h.maps.iterate n hw.1)]] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have hi (n : ℕ) : DifferentiableOn ℂ (f^[n]) upper := by
      induction n with
      | zero => exact differentiableOn_id
      | succ n ih => rw [iterate_succ']; exact h.analytic.differentiableOn.comp ih (h.maps.iterate n)
    have hd (n : ℕ) : DifferentiableOn ℂ (fun w => g (f^[n] w)) S :=
      (hg.differentiableOn.comp (hi n) (h.maps.iterate n)).mono inter_subset_left
    exact ⟨hsum.of_norm_bounded (fun n => hbound n z hs),
      (differentiableOn_tsum_of_summable_norm hsum hd hS hbound).analyticOnNhd hS z hs⟩
  exact ⟨fun z hz => (H z hz).1,fun z hz => (H z hz).2⟩

end Short.Kneser.History
