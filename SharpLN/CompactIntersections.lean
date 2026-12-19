module

public import SharpLN.CompactCuts
public import SharpLN.CompactProducts
public import SharpLN.CompactProjection

@[expose] public section

/-!
# Intersecting compact limits (§7.1)

Use a thickened diagonal in the product of the compact sets, then
project to the first coordinate block. The required source estimates
are for products and closed diagonal neighborhoods of positive width.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n F D G c H d M : ℕ} {A : Assignment}

def diagonalDist (n : ℕ) (z : RealSpace (n+n)) : ℝ :=
  dist (project (left n n) z) (project (right n n) z)

theorem continuous_diagonalDist (n : ℕ) : Continuous (diagonalDist n) :=
  (continuous_project (left n n)).dist (continuous_project (right n n))

theorem projected_diagonal (K L : Compact n) :
    projectSet (left n n) (cut (diagonalDist n) (continuous_diagonalDist n) 0 (product K L))
      = K ⊓ L := by
  apply SetLike.ext
  intro x
  constructor
  · rintro ⟨z, ⟨hz, hr⟩, rfl⟩
    obtain ⟨hk, hl⟩ := (mem_product K L z).mp hz
    have he : project (left n n) z = project (right n n) z :=
      dist_eq_zero.mp (le_antisymm hr dist_nonneg)
    exact ⟨hk, he.symm ▸ hl⟩
  · rintro ⟨hk, hl⟩
    refine ⟨join (x, x), ⟨⟨(x, x), ⟨hk, hl⟩, rfl⟩, ?_⟩, left_join x x⟩
    simp [diagonalDist]

theorem family_inter {K L : Compact n} (hK : K ∈ family A n F D)
    (hL : L ∈ family A n F D) (hg : F+F ≤ G) (hh : G ≤ H)
    (hp : ProductBounds A F D G c)
    (hb : ∀ r > 0, CutBounds A {x | diagonalDist n x ≤ r} G (productDegree D c) H d M) :
    K ⊓ L ∈ family A n H (cutDegree (productDegree D c) d M) := by
  have hc := family_cut (family_product hK hL hg hp) hh (diagonalDist n)
    (continuous_diagonalDist n) hb
  rw [← projected_diagonal]
  exact family_projection hc (left n n)

end

end SharpLN.Presentation
