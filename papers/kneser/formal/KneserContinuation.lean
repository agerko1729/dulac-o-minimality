import KneserUniformizer
import Mathlib.Analysis.Convex.Topology

/-! # Boundary continuation and the inverse graph of the Abel coordinate -/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

variable {L : ℂ} {F ψ ρ : ℂ → ℂ} {A : ℝ → ℝ} {x d : ℝ}

lemma axis (pt : IsUpperFixed L) (hx : x ∈ Icc L.re (Real.exp L.re)) :
    (x:ℂ) ∈ initialRegion L := by
  refine ⟨hx.1,?_,?_,?_⟩
  · simpa [abs_of_pos (pt.re.pos.trans_le hx.1),pt.radius] using hx.2
  · intro e
    have h := congrArg im e
    simp [pt.pos.ne] at h
  · intro e
    have h := congrArg im e
    simp [pt.pos.ne'] at h

lemma Source.axis_closure (h : Source L F) (hx : x ∈ Icc L.re (Real.exp L.re)) :
    (x:ℂ) ∈ closure (region L) := by
  obtain ⟨z,hz,_⟩ := h.representation (z := I) (by simp [upper])
  have he := h.pt.convex.openSegment_subset (axis h.pt hx) (h.pt.tile_subset hz.1)
  have hs : openSegment ℝ (x:ℂ) z ⊆ region L := by
    intro w hw
    refine ⟨he hw,?_⟩
    obtain ⟨a,b,_,hb,_,rfl⟩ := hw
    simpa [upper] using mul_pos hb (show 0 < z.im from hz.2)
  exact closure_mono hs (segment_subset_closure_openSegment (left_mem_segment ..))

lemma Source.continues (h : Source L F) (hA : Spec A) (hr : ∀ x : ℝ, F x = A x)
    (he : ∀ z ∈ region L, ρ (ψ z) = F z + d) (Ψ : ℝ → ℝ) :
    Continues L ψ ρ Ψ ↔ Ψ = (fun x => A x + d) := by
  have hc : Continues L ψ ρ (fun x => A x + d) := by
    refine ⟨fun y => by dsimp; rw [hA.2.2.1]; ring,fun y hy => ?_⟩
    have ha := (h.tiling.analytic_region h.pt (y:ℂ) (axis h.pt hy)).continuousAt
    have ht := ((ha.add (continuousAt_const (y := (d:ℂ)))).tendsto).mono_left
      (nhdsWithin_le_nhds (s := region L))
    change Tendsto (fun w => F w + d) _ (𝓝 (F (y:ℂ) + d)) at ht
    rw [hr,← ofReal_add] at ht
    exact ht.congr' (eventually_mem_nhdsWithin.mono fun w hw => (he w hw).symm)
  refine ⟨fun hΨ => ?_,fun e => e.symm ▸ hc⟩
  funext y
  apply real_induction (P := fun x => Ψ x = A x + d) (a := L.re) _ _ y
  · intro x hx
    have hx' : x ∈ Icc L.re (Real.exp L.re) := ⟨hx.1,hx.2.le⟩
    let _ := mem_closure_iff_nhdsWithin_neBot.mp (h.axis_closure hx')
    exact ofReal_injective (tendsto_nhds_unique (hΨ.2 x hx') (hc.2 x hx'))
  · intro x
    rw [hΨ.1,hA.2.2.1,add_right_comm (A x) 1 d,add_left_inj]

lemma Uniformizer.translate (h : Uniformizer L ψ ρ) (d : ℝ) :
    Uniformizer L ψ (fun w => ρ w + d) := by
  refine ⟨h.analytic.add analyticOnNhd_const,⟨fun _ hw => upper_add (h.bijective.mapsTo hw) d,
    fun _ hu _ hv he => h.bijective.injOn hu hv (add_right_cancel he),?_⟩,?_⟩
  · intro w hw
    obtain ⟨u,hu,he⟩ := h.bijective.surjOn (upper_add hw (-d))
    exact ⟨u,hu,by simp [he]⟩
  · intro w hw
    rw [h.shift w hw]
    ring

theorem normalized_inverse (hA : Spec A) (t : ℝ) (ht : -2 < t) :
    T t = Function.invFun (fun x => A x + 2) (t+2) := by
  have hg := (graph_domain t).mpr ⟨ht,A,hA⟩
  have e : A (T t) = t := by
    rw [T,dite_eq_left hg]
    exact (graph_iff hA t _).mp (Classical.choose_spec hg)
  have hi : Function.Injective (fun x => A x + 2) :=
    fun _ _ he => ((spec_iff A).mp hA).strictMono.injective (add_right_cancel he)
  simpa only [e] using (Function.leftInverse_invFun hi (T t)).symm

end Short.Kneser.History
