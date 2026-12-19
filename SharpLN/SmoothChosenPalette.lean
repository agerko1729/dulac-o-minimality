module

public import SharpLN.FlagLayers
public import SharpLN.StrictPalettes

@[expose] public section

/-!
# Choosing the common directions

Use a unit pole from the standard Euclidean basis.
Its scalar product is positive on every direction.
The spare clearance permits open separation tests.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent FlagDirections
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false

theorem choose_palette {k : ℕ} (hk : 0 < k) :
    ∃ (C : ℕ → Finset (E k)) (l : E k →L[ℝ] ℝ),
      Avoids C ∧ (∀ n, (C n).card ≤ capacity k (width k n)) ∧
        ∀ n v, v ∈ C n → ‖v‖ = 1 ∧ 1/2 ≤ l v := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let e := b ⟨0,hk⟩
  have he : ‖e‖ = 1 := b.norm_eq_one _
  obtain ⟨C,hc,hp,hs⟩ := strict_palettes b e he
  refine ⟨C,innerSL ℝ e,?_,hc,?_⟩
  · simpa only [Avoids,previous,gap,clearance] using hs
  · intro n v hv
    have h := hp n v hv
    refine ⟨h.1,?_⟩
    change 1/2 ≤ ⟪e, v⟫_ℝ
    rw [real_inner_comm]
    exact h.2.le

end
end SharpLN.SmoothSA.Flags
