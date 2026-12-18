module

public import SharpLN.Primitive

@[expose] public section

/-!
# Coordinate projections and permutations of compact presentations (§7.1)
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n m F D : ℕ} {A : Assignment}

def projectSet (e : Fin n ↪ Fin m) : Compact m → Compact n :=
  Compacts.map (project e) (continuous_project e)

theorem continuous_projectSet (e : Fin n ↪ Fin m) : Continuous (projectSet e) :=
  (continuous_project e).compacts_map

theorem Term.projectSet {K : Compact m} (h : Term A K F D) (e : Fin n ↪ Fin m) :
    Term A (projectSet e K) F D := by
  obtain ⟨hp, k, hk, S, g, d, hg, hd, hs, f, x, rfl⟩ := h
  refine ⟨hp, k, hk, S, g, d, hg, hd, hs, e.trans f, x, ?_⟩
  apply SetLike.coe_injective
  change project (e.trans f) '' _ = project e '' (project f '' _)
  exact (Set.image_image (project e) (project f) _).symm

theorem primitive_projection {K : Compact m} (h : K ∈ primitive A m F D)
    (e : Fin n ↪ Fin m) : projectSet e K ∈ primitive A n F D := by
  classical
  obtain ⟨hm, hp, s, hs, hd, rfl⟩ := h
  have hn : n ≤ m := by simpa using Fintype.card_le_of_injective e e.injective
  let f (p : Compact m × ℕ) := (projectSet e p.1, p.2)
  refine ⟨hn.trans hm, hp, s.image f, ?_, ?_, ?_⟩
  · intro p h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    exact (hs t ht).projectSet e
  · exact (Finset.sum_image_le_of_nonneg (fun i _ => Nat.zero_le i.2)).trans hd
  · apply SetLike.ext
    intro x
    change x ∈ (↑((s.image f).sup Prod.fst) : Set (RealSpace n)) ↔
      x ∈ project e '' (↑(s.sup Prod.fst) : Set (RealSpace m))
    rw [mem_union]
    constructor
    · rintro ⟨p, hp, hx⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, (mem_union s _ y).mpr ⟨t, ht, hy⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, ht, hy⟩ := (mem_union s _ y).mp hy
      exact ⟨f t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, y, hy, rfl⟩

/-- Permutations and coordinate projections preserve both budgets. -/
theorem family_projection {K : Compact m} (h : K ∈ family A m F D)
    (e : Fin n ↪ Fin m) : projectSet e K ∈ family A n F D := by
  have hm : MapsTo (projectSet e) (primitive A m F D) (primitive A n F D) :=
    fun _ hL => primitive_projection hL e
  exact hm.closure (continuous_projectSet e) h

end

end SharpLN.Presentation
