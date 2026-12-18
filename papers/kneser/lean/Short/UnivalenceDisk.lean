import Short.UnivalenceCircle

noncomputable section
namespace Short.Kneser.Seam
open Set Filter Function Complex Metric
open scoped Topology
variable {α : Type*} {l : Filter α} {r : α → ℝ} {v : α → ℂ}
  {w L c : ℂ} {F : ℂ → ℂ}

private theorem find_disk (pt : IsUpperFixed L) (hw : w ∈ endRays L) (h0 : w.re = 0) :
    ∃ R : ℝ, 0 < R ∧
      (∀ u ∈ closedBall w R, dotL L u < 0 ∧ 0 < (u*L).re) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u ∈ closedBall w R, center L t u ∈ endCollar L) := by
  have hd : dotL L w < 0 := by
    rw [dotL,h0,zero_mul,zero_add]
    exact mul_neg_of_neg_of_pos hw.2.1 pt.pos
  have he := (pt.ray_signs hw).1
  have hdc : Continuous (dotL L) := by unfold dotL; fun_prop
  have hec : Continuous (fun u => (u*L).re) := by fun_prop
  have ha : ∀ᶠ u in 𝓝 w, dotL L u < 0 ∧ 0 < (u*L).re :=
    (hdc.continuousAt.eventually_lt continuousAt_const hd).and
    (continuousAt_const.eventually_lt hec.continuousAt he)
  have hc : Continuous (fun p : ℝ × ℂ => (center L p.1 p.2,p.2)) := by
    unfold center
    fun_prop
  have ht : Tendsto (fun p : ℝ × ℂ => (center L p.1 p.2,p.2)) (𝓝 (0,w)) (𝓝 (L,w)) := by
    simpa [center] using hc.tendsto (0,w)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (ht.eventually (pt.collar_near_ray hw))
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hV ha)
  refine ⟨R,hR,fun u hu => (hsub hu).2,?_⟩
  filter_upwards [nhdsWithin_le_nhds hU,eventually_mem_nhdsWithin] with t ht ht' u hu
  exact hUV (show (t,u) ∈ U ×ˢ V from ⟨ht,(hsub hu).1⟩) t ht' rfl

theorem EndBound.on_left (hb : EndBound L F c) (pt : IsUpperFixed L)
    (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w))
    (hw : w ∈ endRays L) (hw0 : w.re = 0) :
    Tendsto (fun n => rescaled L F c (r n) (v n)) l (𝓝 0) := by
  obtain ⟨R,hR,hu,ht⟩ := find_disk pt hw hw0
  let g := fun t u => rescaled L F c t u * diskWeight w R u
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, DiffContOnCl ℂ (g t) (ball w R) := by
    filter_upwards [ht] with t ht
    apply DifferentiableOn.diffContOnCl
    intro u hu
    have hc : DifferentiableAt ℂ (center L t) u := by
      unfold center
      simp only [Complex.real_smul]
      fun_prop
    have hd := (endExtension_diff pt hf he (ht _ (closure_ball_subset_closedBall hu))).comp u hc
    have hf' : DifferentiableAt ℂ (rescaled L F c t) u := by
      unfold rescaled
      simp only [Complex.real_smul]
      exact (hd.const_mul _).sub_const _
    have hw' : DifferentiableAt ℂ (diskWeight w R) u := by unfold diskWeight; fun_prop
    exact (hf'.mul hw').differentiableWithinAt
  have hlim : Tendsto (fun n => g (r n) (v n)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hbound := hb.sphere_bound pt hw0 (fun u h => hu u (sphere_subset_closedBall h))
      (half_pos hε)
    filter_upwards [hr.eventually ha,hr.eventually hbound,hv.eventually (ball_mem_nhds w hR)]
      with n ha hb hv
    rw [dist_zero_right]
    exact (norm_le_of_forall_mem_frontier_norm_le isBounded_ball ha
      (fun z hz => hb z (frontier_ball_subset_sphere hz)) (subset_closure hv)).trans_lt
      (half_lt_self hε)
  have hc : Continuous (diskWeight w R) := by unfold diskWeight; fun_prop
  have hn : diskWeight w R w ≠ 0 := by simp [diskWeight,hR.ne']
  have hd := (hc.tendsto w).comp hv
  have h := hlim.div hd hn
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [hd.eventually (eventually_ne_nhds hn)] with n hn
  exact mul_div_cancel_right₀ _ hn

end Short.Kneser.Seam
