module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-!
# Selecting a branch by positive margins

Uniqueness near each point of a continuous section makes its image
relatively open. Completeness of positive margin sets makes the same
image relatively closed, even when the section has no extension to
the boundary of its domain.
-/

open Set Filter Topology
namespace DulacOmin

theorem section_clopen {X V ι : Type*} [TopologicalSpace X] [TopologicalSpace V]
    [T2Space V] [Finite ι] {U : Set X} {S : Set V} {up : X → V} {back : V → X}
    {g : ι → X → ℝ} {m : ι → V → ℝ}
    (ho : IsOpen U) (hu : ∀ x ∈ U, ContinuousAt up x) (hb : Continuous back)
    (hsec : ∀ x ∈ U, back (up x) = x)
    (huniq : ∀ x ∈ U, ∀ᶠ v in 𝓝 (up x), v ∈ S → v = up (back v))
    (hc : ∀ δ : ℝ, 0 < δ → IsClosed {x | x ∈ U ∧ ∀ i, δ ≤ g i x})
    (he : ∀ x ∈ U, ∀ i, m i (up x) = g i x)
    (hm : ∀ v ∈ S, ∀ i, 0 < m i v ∧ ContinuousAt (m i) v) :
    IsClopen {v : S | (v : V) ∈ up '' U} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have hevent : ∀ᶠ w in 𝓝 (v : V), w ∉ up '' U := by
      by_cases hin : back v ∈ U
      · have hv' : up (back v) ≠ v := fun h => hv ⟨back v, hin, h⟩
        have hcont := (hu _ hin).comp hb.continuousAt
        filter_upwards [(hcont.ne_iff_eventually_ne continuousAt_id).mp hv'] with w hw
        rintro ⟨x, hx, rfl⟩
        exact hw (congrArg up (hsec x hx))
      · have hpos : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i, δ < m i v :=
          eventually_all.mpr fun i => eventually_lt_nhds (hm _ v.property i).1
        obtain ⟨δ, hδ, hd⟩ := (eventually_mem_nhdsWithin.and
          (hpos.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
        have hlow : ∀ᶠ w in 𝓝 (v : V), ∀ i, δ < m i w :=
          eventually_all.mpr fun i => (hm _ v.property i).2 (Ioi_mem_nhds (hd i))
        have hout : ∀ᶠ w in 𝓝 (v : V), ¬(back w ∈ U ∧ ∀ i, δ ≤ g i (back w)) :=
          hb.continuousAt ((hc δ hδ).isOpen_compl.mem_nhds (fun h => hin h.1))
        filter_upwards [hlow, hout] with w hw hw'
        rintro ⟨x, hx, rfl⟩
        rw [hsec x hx] at hw'
        exact hw' ⟨hx, fun i => (he x hx i) ▸ (hw i).le⟩
    exact continuous_subtype_val.continuousAt.tendsto.eventually hevent
  · apply isOpen_iff_mem_nhds.mpr
    rintro v ⟨x, hx, hxv⟩
    have hin : back (v : V) ∈ U := by rw [← hxv, hsec x hx]; exact hx
    have hl := huniq x hx
    rw [hxv] at hl
    have hevent : ∀ᶠ w in 𝓝 (v : V), w ∈ S → w ∈ up '' U := by
      filter_upwards [hl, hb.continuousAt (ho.mem_nhds hin)] with w hw hU hs
      exact ⟨back w, hU, (hw hs).symm⟩
    exact (continuous_subtype_val.continuousAt.tendsto.eventually hevent).mono
      fun w hw => hw w.property

end DulacOmin
