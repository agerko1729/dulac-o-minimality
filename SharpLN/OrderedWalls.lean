module

public import SharpLN.WallOrdering

@[expose] public section

/-!
# A finite connected cover between ordered walls (§8.2)

Use the open unit interval in the last coordinate and include
its two endpoints among the walls. Repetitions are harmless.
The cover consists of all interior sections and all intervening
bands. A quadratic count avoids any need to index the walls by
their order or break ties during passage to a limit.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n w : ℕ} {B : Set (RealSpace n)} {s : Finset (Compact (n+1))}

def stripOver (B : Set (RealSpace n)) : Set (RealSpace (n+1)) :=
  {x | Fin.init x ∈ B ∧ x (Fin.last n) ∈ Ioo 0 1}

/-- The width at a base and the comparison tests refer only to
a bounded list of continuous sections. -/
structure OrderedWalls (B : Set (RealSpace n)) (s : Finset (Compact (n+1))) (w : ℕ) where
  height : Fin w → RealSpace n → ℝ
  continuous : ∀ j, ContinuousOn (height j) B
  inside : ∀ j x, x ∈ B → height j x ∈ Icc 0 1
  bottom : ∃ j, ∀ x ∈ B, height j x = 0
  top : ∃ j, ∀ x ∈ B, height j x = 1
  compare : ∀ i j x y, x ∈ B → y ∈ B → height i x < height j x → height i y < height j y
  sections : ∀ j K, K ∈ s → sectionGraph B (height j) ⊆ K ∨
    Disjoint (sectionGraph B (height j)) (K : Set (RealSpace (n+1)))
  edges : ∀ K ∈ s, (Fin.init ⁻¹' B) ∩ rim (Icc 0 1) K ⊆ ⋃ j, sectionGraph B (height j)

namespace OrderedWalls

variable (H : OrderedWalls B s w)

def interiorSection (j : Fin w) : Prop := ∀ x ∈ B, H.height j x ∈ Ioo 0 1

def consecutive (i j : Fin w) : Prop :=
  (∀ x ∈ B, H.height i x < H.height j x) ∧
    ∀ x ∈ B, ∀ k, H.height k x ≤ H.height i x ∨ H.height j x ≤ H.height k x

private theorem is_interior {j : Fin w} {x : RealSpace n} (hx : x ∈ B)
    (ht : H.height j x ∈ Ioo 0 1) : H.interiorSection j := by
  obtain ⟨a, ha⟩ := H.bottom
  obtain ⟨b, hb⟩ := H.top
  intro y hy
  have hlo := H.compare a j x y hx hy (by rw [ha _ hx]; exact ht.1)
  have hhi := H.compare j b x y hx hy (by rw [hb _ hx]; exact ht.2)
  rw [ha _ hy] at hlo
  rw [hb _ hy] at hhi
  exact ⟨hlo, hhi⟩

private theorem is_consecutive {i j : Fin w} {x : RealSpace n} (hx : x ∈ B)
    (ht : H.height i x < H.height j x)
    (hc : ∀ k, H.height k x ≤ H.height i x ∨ H.height j x ≤ H.height k x) :
    H.consecutive i j := by
  refine ⟨fun y hy => H.compare i j x y hx hy ht, fun y hy k => ?_⟩
  rcases hc k with hk | hk
  · exact .inl (not_lt.mp fun h => not_lt.mpr hk (H.compare i k y x hy hx h))
  · exact .inr (not_lt.mp fun h => not_lt.mpr hk (H.compare k j y x hy hx h))

private theorem classify {x : RealSpace n} (hx : x ∈ B) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (∃ j, H.interiorSection j ∧ t = H.height j x) ∨
    (∃ i j, H.consecutive i j ∧ H.height i x < t ∧ t < H.height j x) := by
  classical
  by_cases he : ∃ j, t = H.height j x
  · obtain ⟨j, rfl⟩ := he
    exact Or.inl ⟨j, H.is_interior hx ht, rfl⟩
  right
  let lo := Finset.univ.filter (fun j => H.height j x < t)
  let hi := Finset.univ.filter (fun j => t < H.height j x)
  obtain ⟨a, ha⟩ := H.bottom
  obtain ⟨b, hb⟩ := H.top
  have hl : lo.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha _ hx]; exact ht.1⟩⟩
  have hu : hi.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb _ hx]; exact ht.2⟩⟩
  obtain ⟨i, hi', hl'⟩ := Finset.exists_max_image lo (fun j => H.height j x) hl
  obtain ⟨j, hj, hu'⟩ := Finset.exists_min_image hi (fun j => H.height j x) hu
  have h₁ := (Finset.mem_filter.mp hi').2
  have h₂ := (Finset.mem_filter.mp hj).2
  refine ⟨i, j, H.is_consecutive hx (h₁.trans h₂) ?_, h₁, h₂⟩
  intro k
  rcases lt_trichotomy (H.height k x) t with hk | hk | hk
  · exact Or.inl (hl' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
  · exact (he ⟨k, hk.symm⟩).elim
  · exact Or.inr (hu' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))

abbrev Index (w : ℕ) := Fin w ⊕ (Fin w × Fin w)

open Classical in
def part : Index w → Set (RealSpace (n+1))
  | .inl i => if H.interiorSection i then sectionGraph B (H.height i) else ∅
  | .inr (i, j) => if H.consecutive i j then band B (some (H.height i)) (some (H.height j)) else ∅

theorem covers {x : RealSpace (n+1)} (hx : x ∈ stripOver B) : ∃ i, x ∈ H.part i := by
  rcases H.classify hx.1 hx.2 with ⟨j, hj, he⟩ | ⟨i,j, hij, hl, hu⟩
  · exact ⟨.inl j, by simp [part, hj, sectionGraph, hx.1, he]⟩
  · exact ⟨.inr (i,j), by simp [part, hij, band, hx.1, hl, hu]⟩

theorem sub (i : Index w) : H.part i ⊆ stripOver B := by
  classical
  rcases i with i | ⟨i,j⟩
  · dsimp only [part]
    split_ifs with hi
    · intro x hx
      exact ⟨hx.1, hx.2.symm ▸ hi _ hx.1⟩
    · exact empty_subset _
  · dsimp only [part]
    split_ifs with hij
    · intro x hx
      exact ⟨hx.1, (H.inside i _ hx.1).1.trans_lt (hx.2.1 _ rfl),
        (hx.2.2 _ rfl).trans_le (H.inside j _ hx.1).2⟩
    · exact empty_subset _

private theorem section_connected (hB : IsConnected B) {f : RealSpace n → ℝ}
    (hf : ContinuousOn f B) : IsConnected (sectionGraph B f) := by
  let g (x : RealSpace n) : RealSpace (n+1) := Fin.snoc x (f x)
  have hg : ContinuousOn g B := by
    apply continuousOn_pi.mpr
    refine Fin.lastCases ?_ (fun i => ?_)
    · simpa only [g, Fin.snoc_last] using hf
    · simp only [g, Fin.snoc_castSucc]
      exact (continuous_apply i).continuousOn
  have he : sectionGraph B f = g '' B := by
    ext z
    constructor
    · rintro ⟨hz, he⟩
      refine ⟨Fin.init z, hz, ?_⟩
      unfold g
      rw [← he, Fin.snoc_init_self]
    · rintro ⟨x, hx, rfl⟩
      simp [g, sectionGraph, hx]
  rw [he]
  exact hB.image _ hg

theorem preconnected (hB : IsConnected B) (i : Index w) : IsPreconnected (H.part i) := by
  classical
  rcases i with i | ⟨i,j⟩
  · dsimp only [part]
    split_ifs with hi
    · exact (section_connected hB (H.continuous i)).2
    · exact isPreconnected_empty
  · dsimp only [part]
    split_ifs with hij
    · exact (bounded_band_connected hB (H.continuous i) (H.continuous j) hij.1).2
    · exact isPreconnected_empty

theorem projection (i : Index w) : Fin.init '' H.part i = B ∨ H.part i = ∅ := by
  classical
  have hsub : Fin.init '' H.part i ⊆ B :=
    image_subset_iff.mpr fun _ hx => (H.sub i hx).1
  rcases i with i | ⟨i,j⟩
  · by_cases hi : H.interiorSection i
    · left
      refine Subset.antisymm hsub (fun x hx => ?_)
      exact ⟨Fin.snoc x (H.height i x), by simp [part, sectionGraph, hi, hx], Fin.init_snoc _ _⟩
    · exact .inr (by simp [part, hi])
  · by_cases hij : H.consecutive i j
    · left
      refine Subset.antisymm hsub (fun x hx => ?_)
      obtain ⟨t, hl, hu⟩ := exists_between (hij.1 x hx)
      exact ⟨Fin.snoc x t, by simp [part, band, hij, hx, hl, hu], Fin.init_snoc _ _⟩
    · exact .inr (by simp [part, hij])

private theorem strip_box (hb : B ⊆ Icc 0 1) : stripOver B ⊆ Icc 0 1 := by
  rintro x ⟨hx, ht⟩
  have h := hb hx
  exact ⟨Fin.lastCases ht.1.le (fun i => h.1 i), Fin.lastCases ht.2.le (fun i => h.2 i)⟩

theorem compatible (hB : IsConnected B) (hb : B ⊆ Icc 0 1) (i : Index w)
    {K : Compact (n+1)} (hK : K ∈ s) :
    H.part i ⊆ K ∨ Disjoint (H.part i) (K : Set (RealSpace (n+1))) := by
  classical
  have hsub := (H.sub i).trans (strip_box hb)
  rcases i with i | ⟨i,j⟩
  · dsimp only [part]
    split_ifs with hi
    · exact H.sections i K hK
    · exact .inl (empty_subset _)
  · dsimp only [part]
    split_ifs with hij
    · simp only [part, hij, ↓reduceIte] at hsub
      exact band_compatible H.height hB (H.continuous i) (H.continuous j) hij.1
        hsub (H.edges K hK) hij.2
    · exact .inl (empty_subset _)

end OrderedWalls

/-- All comparison information can be obtained by partitioning
compatibly with the pairwise wall tests on the base. -/
def orderWalls {U : Set (RealSpace n)} (hB : IsConnected B) (hb : B ⊆ U)
    (H : Fin w → RealSpace n → ℝ) (W : Fin w → Compact (n+1))
    (hcont : ∀ j, ContinuousOn (H j) U)
    (hgraph : ∀ j, (W j : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U (H j))
    (hbound : ∀ j x, x ∈ B → H j x ∈ Icc 0 1)
    (hbot : ∃ j, ∀ x ∈ B, H j x = 0) (htop : ∃ j, ∀ x ∈ B, H j x = 1)
    (heq : ∀ i j, B ⊆ wallTest (W i) (W j) ∨ Disjoint B (wallTest (W i) (W j) : Set (RealSpace n)))
    (hmem : ∀ i K, K ∈ s → B ⊆ wallTest (W i) K ∨ Disjoint B (wallTest (W i) K : Set (RealSpace n)))
    (hcover : ∀ K ∈ s, (Fin.init ⁻¹' U) ∩ rim (Icc 0 1) K ⊆ ⋃ j, sectionGraph U (H j)) :
    OrderedWalls B s w where
  height := H
  continuous j := (hcont j).mono hb
  inside := hbound
  bottom := hbot
  top := htop
  compare i j x y hx hy hxy := by
    rcases wall_order (hgraph i) (hgraph j) hB hb ((hcont i).mono hb) ((hcont j).mono hb)
      (heq i j) with h | h | h
    · exact (hxy.ne (h hx)).elim
    · exact h y hy
    · exact (not_lt.mpr (h x hx).le hxy).elim
  sections i K hK := wall_compatible (hgraph i) hb (hmem i K hK)
  edges K hK z hz := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover K hK ⟨hb hz.1, hz.2⟩)
    exact mem_iUnion_of_mem j ⟨hz.1, hj.2⟩

end

end SharpLN.Presentation
