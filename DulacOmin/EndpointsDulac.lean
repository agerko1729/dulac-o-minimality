module

public import DulacOmin.EndpointsSector
public import DulacOmin.Individual

@[expose] public section

/-!
# Dulac maps in the original section coordinates

This proves definability on a sufficiently short one-sided interval.
Two fixed amounts of physical time translate the original sections
inside the neighborhood of the singularity. These section translations
are analytic, and the intervening first hit has a definable graph.
No uniform bound on the time spent near the singularity is needed.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge
namespace DulacOmin.Transport

variable {T : Set Atom} {X : Plane → Plane} {o : Plane} {i j : ℝ → Plane} {f : ℝ → ℝ}

theorem open_interval (a b : ℝ) : Definable T (Ioo a b) :=
  ((DefMap.const a).less DefMap.var).inter (DefMap.var.less (DefMap.const b))

theorem localized_definable (h : IndividualPassage T X o) (ha : AnalyticAt ℝ X o)
    (hi : AnalyticAt ℝ i 0) (hj : AnalyticAt ℝ j 0) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hb : Approaching X o (i 0) (j 0)) (hc : LocalizedGerm X o i j f) :
    ∃ δ > 0, DefMap T (Ioo 0 δ) f := by
  obtain ⟨U,ho,hu,hsub,_,_,_,hdef⟩ := h _ ha.eventually_analyticAt
  have hU : AnalyticOnNhd ℝ X U := fun _ h => hsub h
  obtain ⟨J,hJ,hji,hc⟩ := hc
  obtain ⟨V,hV,hpass⟩ := hc U (ho.mem_nhds hu)
  obtain ⟨W,hwsub,hwo,hwm⟩ := mem_nhds_iff.mp hV
  obtain ⟨a,b,x,y,γ,η,hA,hB,hx,hy,hne,hd⟩ := hb W (hwo.mem_nhds hwm)
  obtain ⟨A⟩ := hA.start ▸ analytic_window (T := T) hA.pos.le hA.run
  obtain ⟨B⟩ := hB.start ▸ analytic_window (T := T) hB.pos.le hB.run
  obtain ⟨D,E,hd₁,he₁,hd₂,he₂,hdj⟩ := normal_separation hA.compact.isClosed hB.compact.isClosed hd
  let k := fun u => A.advance (i u)
  let l := fun u => B.advance (j u)
  have hk : AnalyticAt ℝ k 0 := (A.advance_analytic hA.pos.le A.base).comp hi
  have hl : AnalyticAt ℝ l 0 := (B.advance_analytic hB.pos.le B.base).comp hj
  have hk₀ : k 0 = x := (A.arc hA.pos A.base).endpoint hA
  have hl₀ : l 0 = y := (B.arc hB.pos B.base).endpoint hB
  have hknear : ∀ᶠ u in 𝓝 (0:ℝ), i u ∈ A.U ∧ k u ∈ V ∧ AnalyticAt ℝ k u ∧
      ∀ s ∈ Icc 0 a, A.flow (i u,s) ∈ D := by
    filter_upwards [hi.continuousAt (A.isOpen.mem_nhds A.base),
      hk.continuousAt (hwo.mem_nhds (hk₀.symm ▸ hx)),hk.eventually_analyticAt,
      hi.continuousAt.tendsto.eventually (A.near_arc hA hd₁ hd₂)] with u h₁ h₂ h₃ h₄
    exact ⟨h₁,hwsub h₂,h₃,h₄⟩
  have hlnear : ∀ᶠ u in 𝓝 (0:ℝ), u ∈ J ∧ j u ∈ B.U ∧ l u ∈ V ∧ AnalyticAt ℝ l u ∧ l u ≠ o ∧
      ∀ s ∈ Icc 0 b, B.flow (j u,s) ∈ E := by
    filter_upwards [hJ,hj.continuousAt (B.isOpen.mem_nhds B.base),
      hl.continuousAt (hwo.mem_nhds (hl₀.symm ▸ hy)),hl.eventually_analyticAt,
      hl.continuousAt.eventually_ne (hl₀.symm ▸ hne),
      hj.continuousAt.tendsto.eventually (B.near_arc hB he₁ he₂)] with u h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,hwsub h₃,h₄,h₅,h₆⟩
  obtain ⟨P,hpo,hp,hpd,hpc,hps⟩ := small_open (T := T) hknear
  obtain ⟨Q,hqo,hq,hqd,hqc,hqs⟩ := small_open (T := T) hlnear
  have hP := subset_closure.trans hps
  have hQ := subset_closure.trans hqs
  have hQJ : Q ⊆ J := fun _ hu => (hQ hu).1
  have hQB : j '' Q ⊆ B.U := image_subset_iff.mpr fun _ hu => (hQ hu).2.1
  have hn : o ∉ l '' Q := by
    rintro ⟨z,hz,he⟩
    exact (hQ hz).2.2.2.2.1 he
  have hinj : InjOn l Q := fun _ hu _ hv he =>
    hji (hQJ hu) (hQJ hv) (B.advance_inj hB.pos (hQ hu).2.1 (hQ hv).2.1 he)
  have hr := hdef P Q k l hpd hqd hpc hqc (fun _ hu => (hps hu).2.2.1)
    (fun _ hu => (hqs hu).2.2.2.1) hn
  have hev : ∀ᶠ u in 𝓝[>] (0:ℝ), (u,f u) ∈ sectionGraph X U P Q k l := by
    filter_upwards [hpass,nhdsWithin_le_nhds (hpo.mem_nhds hp),hf (hqo.mem_nhds hq)] with u h hu hv
    obtain ⟨t,ζ,hζ,hno,hstay⟩ := h
    obtain ⟨h₁,h₂,_,h₃⟩ := hP hu
    obtain ⟨_,h₄,h₅,_,_,h₆⟩ := hQ hv
    have ht := hζ.long A B hA.pos hB.pos h₁ h₄ h₃ h₆ hdj
    have hstart : ζ a = k u := hζ.agree (A.arc hA.pos h₁) hA.pos.le (by linarith [hB.pos]) le_rfl
    have hstop : ζ (t-b) = l (f u) :=
      hζ.reverse.agree (B.arc hB.pos h₄) hB.pos.le (by linarith [hA.pos]) le_rfl
    have hm := hstay a (t-b) hA.pos.le (sub_le_self _ hB.pos.le)
      (hstart.symm ▸ h₂) (hstop.symm ▸ h₅)
    have hh := hζ.shorten (V := j '' Q) B hA.pos.le hB.pos ht (mem_image_of_mem j hv) hQB hm
      (fun _ hs he => hno _ hs (image_mono hQJ he))
    rw [hstart,image_image] at hh
    exact ⟨⟨hu,hv⟩,hh⟩
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨δ,hδ,?_⟩
  have he : graphOn (Ioo 0 δ) f = {w | w.1 ∈ Ioo 0 δ} ∩ sectionGraph X U P Q k l := by
    ext ⟨u,v⟩
    change (u ∈ Ioo 0 δ ∧ f u = v) ↔ u ∈ Ioo 0 δ ∧ (u,v) ∈ sectionGraph X U P Q k l
    constructor
    · rintro ⟨hu,rfl⟩
      exact ⟨hu,hs hu⟩
    rintro ⟨hu,hv⟩
    have hz := hs hu
    exact ⟨hu,hinj hz.1.2 hv.1.2 (firstHit_unique hU hz.2 hv.2)⟩
  rw [DefMap,he]
  exact ((open_interval 0 δ).pull (ContinuousLinearMap.fst ℝ ℝ ℝ)).inter hr

theorem sector_definable (h : IndividualPassage T X o) (ha : AnalyticAt ℝ X o)
    (hi : AnalyticAt ℝ i 0) (hj : AnalyticAt ℝ j 0) (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hb : Approaching X o (i 0) (j 0)) (hc : SectorGerm X o i j f) :
    ∃ δ > 0, DefMap T (Ioo 0 δ) f :=
  localized_definable h ha hi hj hf hb hc.localized

end DulacOmin.Transport
