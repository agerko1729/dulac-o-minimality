module

public import SharpLN.PhaseCover
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Counting regular phase crossings on one cut

This supplies the phase call in §4.4 of the annular reduction
at dimension `2n-1`, Euler count `s-1`, and degree `2d`.
The count covers the full cut, including at the boundary of the
counting product. It requires no compactness assumption at punctures.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {ι : Type} [DecidableEq ι] [Fintype ι] {A : Product ι} {B m d : ℕ}
  {i : ι} {l r w : ℝ} (G : Chain A l m B) (T : Tests ι m d)

/-- All regular phase crossings at this radius. -/
def Chain.crossings (i : ι) (c : ℂ) (r : ℝ) : Set (ι → ℂ) :=
  {z | z ∈ Phase.cut A B i r ∧ Phase.rows i c (G.system T z) = 0 ∧
    Phase.Regular (G.system T) i c z}

theorem Phase.regular_counts (S : Phase A B i) (c : ℂ) (F : Finset (ι → ℂ))
    (hf : ∀ z ∈ F, z ∈ G.crossings T i c r ∧ S.Covers z) :
    RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1) (growth B) (2 * d) F.card := by
  classical
  let g := complexify ∘ S.back
  have he (z : ι → ℂ) (hz : z ∈ F) : S.chart true (g z) = z :=
    S.chart_back (hf z hz).2.1
  have hi : Set.InjOn g (F : Set (ι → ℂ)) := fun z hz y hy h =>
    (he z hz).symm.trans ((congrArg (S.chart true) h).trans (he y hy))
  have hz (z : CutVar i → ℂ) (h : z ∈ F.image g) :
      (S.chain G).IsRegularZero (S.tests T c) z := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨⟨hmem, hv, hr⟩, hc⟩ := hf y hy
    refine S.chart_regular G T c (S.back_mem hmem.1 hc) ?_ ?_
    · rwa [S.chart_back hc.1]
    · rwa [S.chart_back hc.1]
  have h := RegularCounts.mk (S.chain G) (S.tests T c) (F.image g) hz
  rwa [Phase.var_card, S.source_card, Finset.card_image_of_injOn hi] at h

/-- The loss beyond the child estimate is just the angular and Cartesian grid size. -/
theorem Chain.phase_sample (hi : i ∈ A.euler) (c : ℂ)
    (F : Finset (ι → ℂ)) (hf : (↑F : Set (ι → ℂ)) ⊆ G.crossings T i c r)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w) :
    (F.card : ℝ) ≤ (100 / Strip.β B) ^ (2 * Fintype.card ι) * w := by
  classical
  let C := Phase.cut A B i r
  obtain ⟨U, hU, hcover⟩ := Phase.cover G.format_ge hi r
  let E (y : C) := Phase.atCenter G.format_ge hi y
  let part (y : C) := F.filter (E y).Covers
  have hin : F ⊆ U.biUnion part := by
    intro z hz
    obtain ⟨y, hy, hdist⟩ := hcover z (hf hz).1
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hz, hdist⟩⟩
  have hb (y : C) : ((part y).card : ℝ) ≤ w := by
    have hdim := ((E y).chain G).dim_le
    rw [Phase.var_card] at hdim
    apply hchild (growth B) (2 * d) _ (G.format_ge.trans (le_growth B)) hdim le_rfl le_rfl
    apply (E y).regular_counts G T (r := r) c
    intro z hz
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hz
    exact ⟨hf ha, hc⟩
  calc
    (F.card : ℝ) ≤ ∑ y ∈ U, ((part y).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hin).trans Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ U, w := Finset.sum_le_sum fun y _ => hb y
    _ = U.card * w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hU hw

/-- Finiteness and the phase bound per cut, uniform in the radius and multiplier. -/
theorem Chain.phase_count (hi : i ∈ A.euler) (c : ℂ) (r : ℝ) (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w) :
    (G.crossings T i c r).Finite ∧
      ((G.crossings T i c r).ncard : ℝ) ≤ (100 / Strip.β B) ^ (2 * Fintype.card ι) * w := by
  let V := (100 / Strip.β B) ^ (2 * Fintype.card ι) * w
  have hv : 0 ≤ V := by
    have := Strip.β_pos G.format_ge
    unfold V
    positivity
  obtain ⟨hfin, hb⟩ := finite_of_bounded_samples (K := ⌊V⌋₊) (s := G.crossings T i c r)
    (fun F hf => Nat.le_floor (G.phase_sample T hi c F hf hw hchild))
  exact ⟨hfin, (Nat.cast_le.mpr hb).trans (Nat.floor_le hv)⟩

end

end SharpLN.Annular
