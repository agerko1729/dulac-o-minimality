module

public import SharpLN.FlagThreshold
import all SharpLN.FlagDirections
import all SharpLN.FlagPalettes

/-!
# Clearance for choosing regular levels on a face

Use the tighter norm bound on unnormalized trial vectors.
This leaves room to make generic cuts above the prescribed
clearance. Each finite palette has the original capacity.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FlagDirections

open Module
open scoped BigOperators InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {k : ℕ}

private theorem extra (b : OrthonormalBasis (Fin k) ℝ E) (e : E) (he : ‖e‖ = 1) (h : ℕ)
    {ι : Type*} [Fintype ι] (S : ι → Submodule ℝ E) (hS : ∀ j, S j ≠ ⊤) (hc : Fintype.card ι ≤ h) :
    ∃ q, ∀ j w, w ∈ S j → (3/2) * (1 / (denominator k h : ℝ)) ≤ ‖direction b e h q - w‖ := by
  classical
  choose u hu hperp using fun j => unit_normal (S j) (hS j)
  let φ : ι ↪ Fin h := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hc)
  let N := Function.extend φ u (fun _ => e)
  have heq (j) : N (φ j) = u j := φ.injective.extend_apply u _ _
  have hn (i) : ‖N i‖ = 1 := by
    by_cases hi : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [heq, hu]
    · simpa [N, Function.extend_apply' _ _ _ hi] using he
  obtain ⟨q, hq⟩ := trial_separates b e h N hn
  obtain ⟨hv, hs, _⟩ := trial_size b e he h q
  refine ⟨q, fun j w hw => ?_⟩
  have hi := abs_real_inner_le_norm (direction b e h q - w) (u j)
  rw [inner_sub_left, hperp j w hw, sub_zero, hu, mul_one] at hi
  refine le_trans ?_ hi
  rw [← clearance]
  simp only [direction, real_inner_smul_left, ← div_eq_inv_mul, abs_div, abs_of_pos hv, le_div_iff₀ hv]
  have hz := hq (φ j)
  rw [heq] at hz
  calc
    (3/2) * (radius k h / 2) * ‖trial b e h q‖ ≤ (3/2) * (radius k h / 2) * (5/4) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (half_pos (radius_pos _ _)).le)
    _ ≤ radius k h := by linarith only [radius_pos k h]
    _ ≤ _ := hz

theorem strict_palettes (b : OrthonormalBasis (Fin k) ℝ E) (e : E) (he : ‖e‖ = 1) :
    ∃ D : ℕ → Finset E,
      (∀ n, (D n).card ≤ capacity k (width k n)) ∧
      (∀ n v, v ∈ D n → ‖v‖ = 1 ∧ 1/2 < ⟪v, e⟫_ℝ) ∧
      ∀ n (W : Submodule ℝ E), finrank ℝ W + n < k →
        ∃ v ∈ D n, ∀ u : Fin n → E, (∀ i, u i ∈ D i.val) →
          ∀ w ∈ W ⊔ Submodule.span ℝ (Set.range u),
            (3/2) * (1 / (denominator k (width k n) : ℝ)) ≤ ‖v - w‖ := by
  classical
  let D := fun n => Finset.univ.image (direction b e (width k n))
  have hc (n) : (D n).card ≤ capacity k (width k n) :=
    Finset.card_image_le.trans (by simp [capacity, Fintype.card_prod, mul_comm])
  refine ⟨D, hc, ?_, ?_⟩
  · intro n v hv
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv
    exact direction_unit_positive b e he _ q
  intro n W hd
  let X := (i : Fin n) → ↥(D i.val)
  have hX : Fintype.card X ≤ width k n := by
    simp only [X, Fintype.card_pi, Fintype.card_coe]
    rw [width_prod]
    exact Finset.prod_le_prod (fun i _ => hc i.val)
  let rays : X → Fin n → E := fun x i => (x i).val
  let S := fun t => W ⊔ Submodule.span ℝ (Set.range (rays t))
  obtain ⟨q, hdist⟩ := extra b e he _ S (fun t => proper b n W hd (rays t)) hX
  refine ⟨direction b e _ q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩
  exact fun u hu w hw => hdist (fun i => ⟨u i, hu i⟩) w hw

end

end SharpLN.FlagDirections
