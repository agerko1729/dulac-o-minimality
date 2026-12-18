module

public import SharpLN.PresentationComponents

@[expose] public section

/-!
# Imposing a closed condition after taking compact limits (§7.1)

Thicken the constraint before cutting an approximant. The Vietoris
basis lets us choose the thickening and the approximant for each
given neighborhood of the desired cut. It also detects empty cuts.
-/

namespace SharpLN.Presentation

open Set TopologicalSpace Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {T : Type*} [TopologicalSpace T] {B C : Set (Compacts T)}

/-- Cut a compact set by a continuous inequality. -/
def cut (f : T → ℝ) (hf : Continuous f) (r : ℝ) (K : Compacts T) : Compacts T :=
  ⟨(K : Set T) ∩ {x | f x ≤ r}, K.isCompact.inter_right (isClosed_le hf continuous_const)⟩

theorem cut_limit (f : T → ℝ) (hf : Continuous f) {K : Compacts T} (hK : K ∈ closure B)
    (h : ∀ L ∈ B, ∀ r > 0, cut f hf r L ∈ C) :
    cut f hf 0 K ∈ closure C := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  rw [Compacts.isTopologicalBasis.mem_nhds_iff, exists_mem_image] at hU
  obtain ⟨v, ⟨hfin, hopen⟩, ⟨hsub, hhit⟩, hU⟩ := hU
  have hop := isOpen_sUnion hopen
  obtain ⟨r, hr, hfar⟩ : ∃ r > 0, ∀ x ∈ (K : Set T) \ ⋃₀ v, r < f x := by
    rcases ((K : Set T) \ ⋃₀ v).eq_empty_or_nonempty with he | hn
    · exact ⟨1, zero_lt_one, by simp [he]⟩
    · obtain ⟨y, hy, hmin⟩ := (K.isCompact.diff hop).exists_isMinOn hn hf.continuousOn
      have hp : 0 < f y := lt_of_not_ge fun hy' => hy.2 (hsub ⟨hy.1, hy'⟩)
      obtain ⟨r, hr, hr'⟩ := exists_between hp
      exact ⟨r, hr, fun x hx => hr'.trans_le (hmin hx)⟩
  have hstay : ∀ᶠ L : Compacts T in 𝓝 K, (L : Set T) ⊆ (⋃₀ v) ∪ {x | r < f x} := by
    apply (Compacts.isOpen_subsets_of_isOpen (hop.union (isOpen_lt continuous_const hf))).mem_nhds
    intro x hx
    by_cases hv : x ∈ ⋃₀ v
    · exact Or.inl hv
    · exact Or.inr (hfar x ⟨hx, hv⟩)
  have he : ∀ᶠ L : Compacts T in 𝓝 K, ∀ V ∈ v, ((L : Set T) ∩ (V ∩ {x | f x < r})).Nonempty := by
    apply (eventually_all_finite hfin).mpr
    intro V hV
    obtain ⟨x, ⟨hx, hx'⟩, hxV⟩ := hhit V hV
    exact (Compacts.isOpen_inter_nonempty_of_isOpen
      ((hopen V hV).inter (isOpen_lt hf continuous_const))).mem_nhds ⟨x, hx, hxV, hx'.trans_lt hr⟩
  obtain ⟨L, ⟨hl, he⟩, hL⟩ := mem_closure_iff_nhds.mp hK _ (hstay.and he)
  refine ⟨cut f hf r L, hU ⟨?_, ?_⟩, h L hL r hr⟩
  · rintro x ⟨hx, hx'⟩
    exact (hl hx).resolve_right (not_lt.mpr (show f x ≤ r from hx'))
  · intro V hV
    obtain ⟨x, hx, hxV, hx'⟩ := he V hV
    exact ⟨x, ⟨hx, (show f x < r from hx').le⟩, hxV⟩

end

end SharpLN.Presentation
