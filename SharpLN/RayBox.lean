module

public import SharpLN.AnnularEmbedding
public import SharpLN.Lateral
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Boxes with individually chosen augmented radii

Clear denominators to express the weak inequalities as closed
conditions in ordinary complex coordinates. Positive inner radii
ensure these inequalities exclude all punctures.
-/

namespace SharpLN.Annular.Product

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} (A : Product ι)

abbrev Coord := ι ⊕ ↥A.euler

def coords (x : ι → ℂ) : A.Coord → ℂ :=
  Sum.elim (A.augment x).1 (A.augment x).2

def walls (R : A.Coord → ℝ) : Set (ι → ℂ) :=
  {x | (∀ j, ‖x j‖ ≤ R (.inl j)) ∧ ∀ k : ↥A.euler, A.inner k.val ≤ R (.inr k) * ‖x k.val‖}

theorem compact_walls (R : A.Coord → ℝ) : IsCompact (A.walls R) := by
  have hb : IsCompact (univ.pi (fun j => Metric.closedBall (0 : ℂ) (R (.inl j)))) :=
    isCompact_univ_pi fun j => isCompact_closedBall 0 (R (.inl j))
  apply hb.of_isClosed_subset
  · simp only [walls, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const).inter
      (isClosed_iInter fun k => isClosed_le continuous_const
        (continuous_const.mul (continuous_apply k.val).norm))
  · intro x hx j _
    exact mem_closedBall_zero_iff.mpr (hx.1 j)

theorem walls_sub {R : A.Coord → ℝ} {s : ℝ}
    (hp : ∀ j ∈ A.euler, 0 < A.inner j) (hs : ∀ k, R k ≤ s) : A.walls R ⊆ A.K s := by
  intro x hx
  refine ⟨fun j => (hx.1 j).trans (hs _), fun j hj => ?_⟩
  have he := hx.2 ⟨j, hj⟩
  refine ⟨?_, he.trans (mul_le_mul_of_nonneg_right (hs _) (norm_nonneg _))⟩
  intro h
  simp only [h, norm_zero, mul_zero] at he
  exact (hp j hj).not_ge he

theorem compact_K (s : ℝ) (hp : ∀ j ∈ A.euler, 0 < A.inner j) : IsCompact (A.K s) := by
  have he : A.walls (fun _ => s) = A.K s := Subset.antisymm (A.walls_sub hp (fun _ => le_rfl))
    (fun _ h => ⟨h.1, fun j => (h.2 _ j.property).2⟩)
  rw [← he]
  exact A.compact_walls _

theorem coords_bound {s : ℝ} {x : ι → ℂ} (hx : x ∈ A.K s) (k : A.Coord) :
    ‖A.coords x k‖ ≤ s := by
  cases k with
  | inl j => exact hx.1 j
  | inr j => exact ((A.mem_K_iff s x).mp hx).2 _ j.property |>.2

theorem coords_walls {R : A.Coord → ℝ} {x : ι → ℂ} (hx : x ∈ A.walls R)
    (hn : ∀ j ∈ A.euler, x j ≠ 0) (k : A.Coord) : ‖A.coords x k‖ ≤ R k := by
  cases k with
  | inl j => exact hx.1 j
  | inr j =>
    change ‖(A.inner j.val : ℂ) / x j.val‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg _ j.property)]
    exact (div_le_iff₀ (norm_pos_iff.mpr (hn _ j.property))).mpr (hx.2 j)

theorem walls_nhds [Fintype ι] {R : A.Coord → ℝ} {x : ι → ℂ}
    (hn : ∀ j ∈ A.euler, x j ≠ 0) (hx : ∀ k, ‖A.coords x k‖ < R k) :
    A.walls R ∈ 𝓝 x := by
  have ho (j : ι) : ∀ᶠ y in 𝓝 x, ‖y j‖ < R (.inl j) :=
    (isOpen_lt (continuous_apply j).norm continuous_const).mem_nhds (hx (.inl j))
  have hi (j : ↥A.euler) : ∀ᶠ y in 𝓝 x, A.inner j.val < R (.inr j) * ‖y j.val‖ := by
    have h := hx (.inr j)
    change ‖(A.inner j.val : ℂ) / x j.val‖ < _ at h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg _ j.property),
      div_lt_iff₀ (norm_pos_iff.mpr (hn _ j.property))] at h
    exact (isOpen_lt continuous_const (continuous_const.mul (continuous_apply j.val).norm)).mem_nhds h
  filter_upwards [eventually_all.mpr ho, eventually_all.mpr hi] with y h₁ h₂
  exact ⟨fun j => (h₁ j).le, fun j => (h₂ j).le⟩

end

end SharpLN.Annular.Product
