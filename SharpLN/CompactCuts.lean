module

public import SharpLN.Primitive
public import SharpLN.LimitCuts

@[expose] public section

/-!
# Constraints on projections of components (§7.1)

Count the components of the constrained *whole* source. Components
meeting the originally selected part lie entirely inside it. This
gives a cost for the cut that does not require a definition for any
single component in the source language.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n m F D G c M : ℕ} {A : Assignment}

/-- Present the image of any component-saturated part of a whole
source. The estimate includes the case of an empty source. -/
theorem primitive_selection (e : Fin n ↪ Fin m) (S : Compact m) (hn : n ≤ F)
    (hm : m ≤ F) (hd : A m (S : Set (RealSpace m)) F D)
    (hc : b₀ (S : Set (RealSpace m)) ≤ M) (Y : Set (RealSpace m))
    (hY : Y ⊆ (S : Set (RealSpace m)))
    (hsat : ∀ x ∈ Y, connectedComponentIn (S : Set (RealSpace m)) x ⊆ Y) :
    ∃ K ∈ primitive A n F (M * (D+1) + 1), (K : Set (RealSpace n)) = project e '' Y := by
  classical
  let Q := ConnectedComponents (S : Set (RealSpace m))
  change ENat.card Q ≤ M at hc
  have : Finite Q := by
    rcases finite_or_infinite Q with hf | hi
    · exact hf
    · rw [ENat.card_eq_top_of_infinite] at hc
      simp at hc
  let _ := Fintype.ofFinite Q
  have hsize : Fintype.card Q ≤ M := by
    simpa only [ENat.card_eq_coe_fintype_card, Nat.cast_le] using hc
  choose r hr using (ConnectedComponents.surjective_coe (α := (S : Set (RealSpace m))))
  let s := Finset.univ.filter (fun i : Q => (r i).val ∈ Y)
  let q (i : Q) := projected e S (r i)
  have hq (i : Q) : Term A (q i) F (D+1) :=
    ⟨by omega, m, hm, S, F, D, le_rfl, by omega, hd, e, r i, rfl⟩
  have hs : s.card ≤ M := (Finset.card_le_univ s).trans hsize
  refine ⟨s.sup q, primitive_mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) 1)
    (primitive_unions hn s q (fun i _ => (hq i).primitive hn)), ?_⟩
  ext x
  rw [mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    change x ∈ (projected e S (r i) : Set (RealSpace n)) at hx
    rw [coe_projected] at hx
    exact image_mono (hsat _ (Finset.mem_filter.mp hi).2) hx
  · rintro ⟨y, hy, rfl⟩
    let z : (S : Set (RealSpace m)) := ⟨y, hY hy⟩
    let i := ConnectedComponents.mk z
    have hz : z ∈ connectedComponent (r i) := ConnectedComponents.coe_eq_coe'.mp (hr i).symm
    have hr' : (r i).val ∈ Y := by
      apply hsat y hy
      rw [connectedComponentIn_eq_image (hY hy)]
      exact ⟨r i, ConnectedComponents.coe_eq_coe'.mp (hr i), rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, y, ⟨z, hz, rfl⟩, rfl⟩

/-- What must be proved about sources for a specific target constraint.
Both the degree and the component bound here apply to the cut source. -/
def CutBounds (A : Assignment) (Z : Set (RealSpace n)) (F D G c M : ℕ) : Prop :=
  ∀ m ≤ F, ∀ (S : Compact m) (F' d : ℕ), F' ≤ F → d ≤ D →
    A m (S : Set (RealSpace m)) F' d → ∀ e : Fin n ↪ Fin m,
      A m ((S : Set (RealSpace m)) ∩ project e ⁻¹' Z) G c ∧
      b₀ ((S : Set (RealSpace m)) ∩ project e ⁻¹' Z) ≤ M

theorem Term.cut {K : Compact n} (h : Term A K F D) (hn : n ≤ F) (hg : F ≤ G)
    (f : RealSpace n → ℝ) (hf : Continuous f) (r : ℝ)
    (hb : CutBounds A {x | f x ≤ r} F D G c M) :
    Presentation.cut f hf r K ∈ Presentation.primitive A n G (M * (c+1) + 1) := by
  obtain ⟨_, m, hm, S, F', d, hf', hd, hS, e, x, rfl⟩ := h
  obtain ⟨ht, hsize⟩ := hb m hm S F' d hf' hd hS e
  let T := Presentation.cut (f ∘ project e) (hf.comp (continuous_project e)) r S
  let C := connectedComponentIn (S : Set (RealSpace m)) x
  let Y := (T : Set (RealSpace m)) ∩ C
  have hsub : (T : Set (RealSpace m)) ⊆ S := inter_subset_left
  have hs : ∀ y ∈ Y, connectedComponentIn (T : Set (RealSpace m)) y ⊆ Y := by
    intro y hy z hz
    have he : C = connectedComponentIn (S : Set (RealSpace m)) y := connectedComponentIn_eq hy.2
    refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    rw [he]
    exact connectedComponentIn_mono y hsub hz
  obtain ⟨L, hL, he⟩ := primitive_selection e T (hn.trans hg) (hm.trans hg)
    ht hsize Y inter_subset_left hs
  suffices Presentation.cut f hf r (projected e S x) = L from this.symm ▸ hL
  apply SetLike.coe_injective
  rw [he]
  change (projected e S x : Set (RealSpace n)) ∩ {z | f z ≤ r} = project e '' Y
  rw [coe_projected]
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, ht⟩
    exact ⟨y, ⟨⟨connectedComponentIn_subset _ _ hy, ht⟩, hy⟩, rfl⟩
  · rintro ⟨y, ⟨⟨_, ht⟩, hy⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, ht⟩

/-- A bound for the summed positive degrees after a closed cut. -/
def cutDegree (D c M : ℕ) := D * (M * (c+1) + 1) + 1

theorem primitive_cut {K : Compact n} (h : K ∈ primitive A n F D) (hg : F ≤ G)
    (f : RealSpace n → ℝ) (hf : Continuous f) (r : ℝ)
    (hb : CutBounds A {x | f x ≤ r} F D G c M) :
    cut f hf r K ∈ primitive A n G (cutDegree D c M) := by
  obtain ⟨hn, _, s, hs, hd, rfl⟩ := h
  let q (i : Compact n × ℕ) := cut f hf r i.1
  have hq : ∀ i ∈ s, q i ∈ primitive A n G (M * (c+1) + 1) := by
    intro i hi
    have hi' : i.2 ≤ D := (Finset.single_le_sum (fun j _ => Nat.zero_le j.2) hi).trans hd
    exact ((hs i hi).mono le_rfl hi').cut hn hg f hf r hb
  have he : cut f hf r (s.sup Prod.fst) = s.sup q := by
    apply SetLike.ext
    intro x
    change (x ∈ (↑(s.sup Prod.fst) : Set (RealSpace n)) ∧ f x ≤ r) ↔
      x ∈ (↑(s.sup q) : Set (RealSpace n))
    rw [mem_union, mem_union]
    constructor
    · rintro ⟨⟨i, hi, hx⟩, hf⟩
      exact ⟨i, hi, hx, hf⟩
    · rintro ⟨i, hi, hx, hf⟩
      exact ⟨⟨i, hi, hx⟩, hf⟩
  rw [he]
  exact primitive_mono le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (primitive_size s hs hd)) 1)
    (primitive_unions (hn.trans hg) s q hq)

theorem family_cut {K : Compact n} (h : K ∈ family A n F D) (hg : F ≤ G)
    (f : RealSpace n → ℝ) (hf : Continuous f)
    (hb : ∀ r > 0, CutBounds A {x | f x ≤ r} F D G c M) :
    cut f hf 0 K ∈ family A n G (cutDegree D c M) :=
  cut_limit f hf h (fun _ hL r hr => primitive_cut hL hg f hf r (hb r hr))

end

end SharpLN.Presentation
