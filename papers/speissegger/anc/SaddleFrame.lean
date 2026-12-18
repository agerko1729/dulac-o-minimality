module
public import SaddleQuestion
public import DulacOmin.FamiliesFrame

/-! One eigenbasis suffices, including at nearby parameter values. -/
@[expose] public section
noncomputable section
open Set Metric Topology Filter Dulac Hilbert16 DulacOmin DulacOmin.Cone
namespace Speissegger.Saddle
set_option autoImplicit false

variable {m : ℕ} {V : Param m × Plane → Plane} {a : Param m} {o : Plane}

theorem local_frame (ha : AnalyticAt ℝ V (a,o))
    (hs : Simple (fderiv ℝ (fun z => V (a,z)) o)) :
    ∃ e : Plane ≃L[ℝ] Plane, ∃ R > (0:ℝ),
      AnalyticOnNhd ℝ (frameField e V) (closedBall (a,e.symm o) R) ∧
      closedBall (a,e.symm o) R ⊆ gapLocus (frameField e V) := by
  obtain ⟨e,p,q,hpq,hp,hq⟩ := diagonalize hs
  let W := frameField e V
  let c := (a,e.symm o)
  have hA : AnalyticAt ℝ V (a,e (e.symm o)) := by rwa [e.apply_symm_apply]
  have hlin : AnalyticAt ℝ (fun w : Param m × Plane => (w.1,e w.2)) c :=
    analyticAt_fst.prod ((e.analyticAt _).comp analyticAt_snd)
  have hw : AnalyticAt ℝ W c := (e.symm.analyticAt _).comp (hA.comp_of_eq hlin rfl)
  have hframe (v : Plane) : jac W c v = e.symm (fderiv ℝ (fun z => V (a,z)) o (e v)) := by
    have h₀ : AnalyticAt ℝ (fun z => V (a,z)) (e (e.symm o)) :=
      hA.comp (analyticAt_const.prod analyticAt_id)
    have h₁ := DFunLike.congr_fun (e.symm.hasFDerivAt.comp (e.symm o)
      (h₀.differentiableAt.hasFDerivAt.comp (e.symm o) e.hasFDerivAt)).fderiv v
    rw [jac_eq hw]
    change fderiv ℝ (fun z => W (a,z)) (e.symm o) v =
      e.symm (fderiv ℝ (fun z => V (a,z)) (e (e.symm o)) (e v)) at h₁
    rwa [e.apply_symm_apply] at h₁
  have hgap : c ∈ gapLocus W := by
    simp only [gapLocus,mem_ofPred_eq,hframe,hp,hq,sub_self,abs_zero]
    exact sub_pos.mpr hpq
  have hcont (v : Plane) : ContinuousAt (fun z => jac W z v) c :=
    (ContinuousLinearMap.apply ℝ Plane v).continuous.continuousAt.comp (analytic_jac hw).continuousAt
  have hG : gapLocus W ∈ 𝓝 c :=
    ((hcont (0,1)).fst.sub (hcont (1,0)).snd).abs.eventually_lt
      ((hcont (1,0)).fst.sub (hcont (0,1)).snd) hgap
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hw.eventually_analyticAt.and hG)
  have hi := (closedBall_subset_ball (half_lt_self hr)).trans hd
  exact ⟨e,r/2,half_pos hr,fun z hz => (hi hz).1,fun z hz => (hi hz).2⟩

/-- Pull back both the closed domain and the independent open-time mask. -/
theorem pull_frame (e : Plane ≃L[ℝ] Plane) (r : ℝ) (H : Set (Param m × Plane)) :
    passages V (box a o e r) H = {w | (w.1,e.symm w.2.1,e.symm w.2.2) ∈
      passages (frameField e V) (ball (a,e.symm o) r) (frameRegion e H)} := by
  ext ⟨b,x,y⟩
  constructor
  · rintro ⟨T,u,⟨ht,hd,hn,hi,hc⟩,hx,hy⟩
    refine ⟨T,e.symm ∘ u,⟨ht,?_,?_,?_,?_⟩,congrArg e.symm hx,congrArg e.symm hy⟩
    · intro t hs
      change HasDerivAt (e.symm ∘ u) (e.symm (V (b,e (e.symm (u t))))) t
      rw [e.apply_symm_apply]
      exact e.symm.hasFDerivAt.comp_hasDerivAt t (hd t hs)
    · intro t hs
      change e.symm (V (b,e (e.symm (u t)))) ≠ 0
      rw [e.apply_symm_apply]
      exact fun h => hn t hs (e.symm.injective (h.trans (map_zero e.symm).symm))
    · intro t hs
      change (b,e (e.symm (u t))) ∈ H
      rw [e.apply_symm_apply]
      exact hi t hs
    exact hc
  · rintro ⟨T,u,⟨ht,hd,hn,hi,hc⟩,hx,hy⟩
    refine ⟨T,e ∘ u,⟨ht,?_,?_,hi,?_⟩,(congrArg e hx).trans (e.apply_symm_apply x),
      (congrArg e hy).trans (e.apply_symm_apply y)⟩
    · intro t hs
      exact (e.hasFDerivAt.comp_hasDerivAt t (hd t hs)).congr_deriv (e.apply_symm_apply _)
    · intro t hs hh
      exact hn t hs ((congrArg e.symm hh).trans (map_zero e.symm))
    · intro t hs
      change (b,e.symm (e (u t))) ∈ ball (a,e.symm o) r
      rw [e.symm_apply_apply]
      exact hc t hs

end Speissegger.Saddle
