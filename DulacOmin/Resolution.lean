module

public import DulacOmin.ResolutionGerms

@[expose] public section

/-!
# The local passage theorem given a planar resolution

This formalizes the argument for analytic topological saddles in §8.2
after resolution. The input consists of a topological
orbital chart and local desingularization data over the origin. The
analytic geometry, including existence of such data by real point
blow-ups, is a hypothesis. The finite chart cover, the bound on
transverse meetings, the exceptional-level test and the definability
of the transition graph are conclusions.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

variable {M : Type} [TopologicalSpace M]

/-- Only properness over a neighborhood of the marked point is
needed. The preimage of one such neighborhood must be compact. -/
structure Resolved (V : Plane → Plane) (U : Set Plane) (proj : M → Plane) : Prop where
  cont : Continuous proj
  onto : range proj ∈ 𝓝 (0 : Plane)
  proper : ∃ K ∈ 𝓝 (0 : Plane), IsCompact (proj ⁻¹' K)
  charts : ∀ x, proj x = 0 → Nonempty (ChartGerm V U proj x)

variable {T : Set Atom} {V : Plane → Plane} {U Z : Set Plane} {proj : M → Plane}

theorem Resolved.atlas (h : Resolved V U proj) (hs : Supply T)
    (ha : AnalyticOnNhd ℝ V U) (hu : U ∈ 𝓝 (0 : Plane)) (hz : V 0 = 0) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧ ∃ (ι : Type) (_ : Finite ι)
      (C : ι → Set Plane) (S : ι × Fin 4 → Side U), Atlas T V U W C S := by
  classical
  obtain ⟨K,hK,hc⟩ := h.proper
  let E := proj ⁻¹' {0}
  have hE : IsCompact E := hc.of_isClosed_subset (isClosed_singleton.preimage h.cont)
    (preimage_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hK)))
  have hh (x : E) : ∃ (C : Set Plane) (S : Fin 4 → Side U) (H : Set M),
      IsOpen C ∧ C ⊆ U ∧ Definable T {p : Plane × Plane | Tangency.SameLeaf V C p.1 p.2} ∧
        frontier C ⊆ {0} ∪ ⋃ i, (S i).trace ∧ IsOpen H ∧ x.val ∈ H ∧
        ∀ y ∈ H, proj y ≠ 0 → proj y ∈ C := by
    obtain ⟨A⟩ := h.charts x x.property
    obtain ⟨C,S,ho,hi,hd,hf,he⟩ := A.rectangle hs ha
    obtain ⟨H,hh',hh₁,hh₂⟩ := mem_nhds_iff.mp he
    exact ⟨C,S,H,ho,hi,hd,hf,hh₁,hh₂,hh'⟩
  choose C S H ho hi hd hf hH hmem hproj using hh
  obtain ⟨J,hcover⟩ := hE.elim_finite_subcover H hH
    (fun x hx => mem_iUnion_of_mem (⟨x,hx⟩ : E) (hmem ⟨x,hx⟩))
  let B := ⋃ i ∈ J, H i
  have hB : IsOpen B := isOpen_biUnion (fun i _ => hH i)
  let D := proj '' (proj ⁻¹' K ∩ Bᶜ)
  have hD : IsClosed D := ((hc.inter_right hB.isClosed_compl).image h.cont).isClosed
  have h₀ : (0 : Plane) ∉ D := by
    rintro ⟨x,⟨_,hx⟩,he⟩
    exact hx (hcover he)
  obtain ⟨W,hW,hw,hz'⟩ := mem_nhds_iff.mp (inter_mem hu (inter_mem h.onto
    (inter_mem hK (hD.isOpen_compl.mem_nhds h₀))))
  refine ⟨W,hw,hz',fun _ hx => (hW hx).1,J,inferInstance,fun j => C j,
    fun j => S j.1 j.2,fun j => ho j,fun j => hi j,?_,?_,fun j => hd j⟩
  · intro x hx hn
    obtain ⟨_,⟨y,hy⟩,hk,he⟩ := hW hx
    have hy' : y ∈ B := by
      by_contra hh
      exact he ⟨y,⟨show proj y ∈ K by rw [hy]; exact hk,hh⟩,hy⟩
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy'
    have hne : proj y ≠ 0 := fun hg => hn (by rw [← hy,hg,hz])
    exact ⟨⟨i,hi⟩,hy ▸ hproj i y hi' hne⟩
  intro x _ hn j hj
  rcases hf j hj with h₀ | hg
  · exact (hn (by rw [mem_singleton_iff.mp h₀,hz])).elim
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  exact ⟨(j,i),hi⟩

/-- Any one-sided transition prescribed by regular passages in a
sufficiently small common neighborhood has a definable graph. -/
theorem Resolved.passage (h : Resolved V U proj) (hs : Supply T) (hc : ComponentTheorem T)
    {e : U ≃ₜ Z} (he : OrbitalChart V U Z e) (hu : IsOpen U) (hz : IsOpen Z)
    (h₀ : 0 ∈ U) (hv : V 0 = 0) (ha : AnalyticOnNhd ℝ V U) :
    ∃ W, IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧ ∀ (s t : Section V U) (D : ℝ → ℝ),
      (∀ x ∈ s.interval, D x ∈ t.interval ∧
        Runs V (Cone.regular V W) (s.curve x) (t.curve (D x))) →
      DefMap T s.interval D := by
  obtain ⟨W,hwo,hw₀,hsub,ι,hi,C,S,hA⟩ := h.atlas hs ha (hu.mem_nhds h₀) hv
  let _ := hi
  exact ⟨W,hwo,hw₀,hsub,fun s t _ hd => hA.passage hc he hu hz ha s t hd⟩

end DulacOmin.Resolution
