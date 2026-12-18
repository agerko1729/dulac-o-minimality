import Short.TilingConverse
import Short.TilingSign
import Short.TilingEnd
import Short.TilingCount

/-! Identify the canonical graph using only the original region,
holomorphic injectivity and the normalized real Abel equation. -/
noncomputable section
open Set
namespace Short.Kneser

theorem InitialData.spec {A : ℝ → ℝ} (h : InitialData A) : Spec A := by
  obtain ⟨han,hn,he,L,F,hf,h0,hπ,hF,hi,hr⟩ := h
  let pt : IsUpperFixed L := ⟨hf,h0,hπ⟩
  have ha := isUnivalentAbel_of_initialRegion han hn he pt hF hi hr
  have H := initialMap_of_real pt hF hi hr he
  have hu := upper_end pt hF H.seam (H.positive ha hr)
  have hT := H.tiling hu (H.reflection hr) A ha hr
  exact (spec_iff A).mpr ⟨han,hn,he,L.re,F,pt.re,hT,hr⟩

theorem initialData_iff_spec (A : ℝ → ℝ) : InitialData A ↔ Spec A :=
  ⟨InitialData.spec, Spec.initial⟩

theorem classical_reduction (hom : Short.KneserTheorem) : ClassicalTheorem := by
  refine ⟨initialData_iff_spec, ?_⟩
  intro A T h hleft
  have hspec := h.spec
  have ha := ((spec_iff A).mp hspec).univalent
  have ho := (hom A T ha.analytic ha.normalized ha.abel ha.complex hleft).2.2.2
  refine ⟨?_,ho,Full.fromGraph ho⟩
  intro t x
  rw [graph_iff hspec t x]
  constructor
  · intro he
    subst t
    exact ⟨show A x ∈ Ioi (-2) by rw [← ha.range_eq]; exact mem_range_self x, hleft x⟩
  · rintro ⟨ht,rfl⟩
    obtain ⟨y,rfl⟩ : t ∈ range A := by rw [ha.range_eq]; exact ht
    rw [hleft]

end Short.Kneser
