module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing a ray in Lemma 2.1

The new ray may have norm less than one after projection to the
orthogonal complement of earlier rays. The argument works even when
the tangent image has dropped rank.
-/

public section

set_option autoImplicit false

namespace SharpLN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Separation of a short vector from a line gives the reverse angle
estimate with the same constant. -/
theorem ray_separation (v w : E) (c : ℝ) (hc : 0 ≤ c) (hv : ‖v‖ ≤ 1)
    (hsep : ∀ t : ℝ, c ≤ ‖v - t • w‖) (r : ℝ) :
    c * ‖w‖ ≤ ‖w - r • v‖ := by
  by_cases hw : w = 0
  · subst w
    simp
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let t := r * ‖v‖ ^ 2 / ‖w‖ ^ 2
  have heq : ‖w - r • v‖ ^ 2 * ‖v‖ ^ 2 = ‖v - t • w‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm v w]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [t]
    field_simp
  have hle : (c * ‖w‖) ^ 2 ≤ ‖w - r • v‖ ^ 2 := by
    calc
      (c * ‖w‖) ^ 2 = c ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖v - t • w‖ ^ 2 * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (hsep t) 2) (sq_nonneg _)
      _ = ‖w - r • v‖ ^ 2 * ‖v‖ ^ 2 := heq.symm
      _ ≤ ‖w - r • v‖ ^ 2 := by
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
  exact (sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)).mp hle

/-- One step of (2.5). The separation condition involves all the old
rays, while the lower bound in the conclusion holds for every linear
combination of both the old and the new rays. -/
theorem add_ray (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (v w : E) (a c : ℝ) (hc : 0 ≤ c) (hv : ‖v‖ ≤ 1)
    (hprev : ∀ z ∈ V, a ≤ ‖w - z‖)
    (hsep : ∀ t : ℝ, ∀ z ∈ V, c ≤ ‖v - t • w - z‖)
    {p : E} (hp : p ∈ V ⊔ Submodule.span ℝ {v}) :
    c * a ≤ ‖w - p‖ := by
  obtain ⟨z, hz, _, hy, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  let P := Vᗮ.starProjection
  have hle (x : E) : ‖P x‖ ≤ ‖x‖ := Vᗮ.norm_starProjection_apply_le x
  have hproj (x : E) : P x = x - V.starProjection x :=
    Submodule.starProjection_orthogonal_val x
  have hbase : a ≤ ‖P w‖ := by
    rw [hproj]
    exact hprev _ (V.starProjection_apply_mem w)
  have hline (t : ℝ) : c ≤ ‖P v - t • P w‖ := by
    rw [← map_smul, ← map_sub, hproj]
    exact hsep t _ (V.starProjection_apply_mem _)
  have hz0 : P z = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hz
  calc
    c * a ≤ c * ‖P w‖ := mul_le_mul_of_nonneg_left hbase hc
    _ ≤ ‖P w - r • P v‖ :=
      ray_separation (P v) (P w) c hc ((hle v).trans hv) hline r
    _ = ‖P (w - (z + r • v))‖ := by rw [map_sub, map_add, hz0, zero_add, map_smul]
    _ ≤ ‖w - (z + r • v)‖ := hle _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The tangent images need not be nested. At step `j+1` each
individual vector must be a limit of vectors at step `j`. -/
theorem flag_angle [FiniteDimensional ℝ E] (L : X →L[ℝ] E)
    (T : ℕ → Set X) (V : ℕ → Submodule ℝ E) (v : ℕ → E)
    (b : ℝ) (c : ℕ → ℝ) (k : ℕ)
    (hzero : V 0 = ⊥)
    (hnext : ∀ j < k, V (j+1) = V j ⊔ Submodule.span ℝ {v j})
    (hinit : ∀ w ∈ T 0, b * ‖w‖ ≤ ‖L w‖)
    (htan : ∀ j < k, T (j+1) ⊆ closure (T j))
    (hc : ∀ j < k, 0 ≤ c j) (hv : ∀ j < k, ‖v j‖ ≤ 1)
    (hsep : ∀ j < k, ∀ w ∈ T (j+1), ∀ t : ℝ, ∀ z ∈ V j,
      c j ≤ ‖v j - t • L w - z‖) :
    ∀ j ≤ k, ∀ w ∈ T j, ∀ z ∈ V j,
      (b * ∏ i ∈ Finset.range j, c i) * ‖w‖ ≤ ‖L w - z‖ := by
  intro j
  induction j with
  | zero =>
    intro _ w hw z hz
    have : z = 0 := by simpa [hzero] using hz
    simpa [this] using hinit w hw
  | succ j ih =>
    intro hj w hw z hz
    have hj' : j < k := hj
    let B := b * ∏ i ∈ Finset.range j, c i
    have hprev (y : E) (hy : y ∈ V j) : B * ‖w‖ ≤ ‖L w - y‖ := by
      have hclosed : IsClosed {x : X | B * ‖x‖ ≤ ‖L x - y‖} :=
        isClosed_le (continuous_const.mul continuous_norm) (L.continuous.sub continuous_const).norm
      exact closure_minimal (fun x hx => ih hj'.le x hx y hy) hclosed (htan j hj' hw)
    rw [hnext j hj'] at hz
    calc
      (b * ∏ i ∈ Finset.range (j+1), c i) * ‖w‖ = c j * (B * ‖w‖) := by
        rw [Finset.prod_range_succ]
        dsimp [B]
        ring
      _ ≤ ‖L w - z‖ := add_ray (V j) (v j) (L w) _ _ (hc j hj') (hv j hj')
        hprev (hsep j hj' w hw) hz

/-- Stability along the straight homotopy from the identity to the
factor `A` in (2.2). In applications `w` is the image under `B`
of a tangent vector. -/
theorem perturbed_angle (L : X →L[ℝ] E) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (w Aw : X) (z : E) (b η t : ℝ) (ht : t ∈ Set.Icc 0 1)
    (hang : b * ‖w‖ ≤ ‖L w - z‖) (hpert : ‖Aw - w‖ ≤ η * ‖w‖) :
    (b - η) * ‖w‖ ≤ ‖L (w + t • (Aw - w)) - z‖ := by
  have hstep : ‖L (t • (Aw - w))‖ ≤ η * ‖w‖ := calc
    _ ≤ ‖t • (Aw - w)‖ := hL _
    _ = t * ‖Aw - w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    _ ≤ ‖Aw - w‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
    _ ≤ _ := hpert
  have hsum : ‖L w - z‖ ≤ ‖L (w + t • (Aw - w)) - z‖ + ‖L (t • (Aw - w))‖ := by
    have h := norm_sub_le (L (w + t • (Aw - w)) - z) (L (t • (Aw - w)))
    rwa [map_add, sub_right_comm, add_sub_cancel_right, ← map_add] at h
  rw [sub_mul]
  linarith

end SharpLN
