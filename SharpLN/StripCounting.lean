module

public import SharpLN.StripChains
public import SharpLN.TransverseSlices
public import SharpLN.AnnularGrid
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Individual strips of arbitrary scale

Pull back each regular zero using a chart covering it. Overlaps
are harmless for the upper bound. All the child systems have
the same dimension, exactly one fewer Euler coordinate, and test
degree at most the original one.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}

/-- Regularity for the full system, allowing a larger counting product. -/
def Chain.RegularOn (G : Chain A l m B) (T : Tests ι m d) (R : ℝ) (z : ι → ℂ) : Prop :=
  z ∈ A.K R ∧ G.system T z = 0 ∧ Function.Bijective (fderiv ℂ (G.system T) z)

theorem Strip.regular_back (S : Strip A B) (G : Chain A l m B) (T : Tests ι m d)
    {y : ι → ℂ} (hy : G.RegularOn T (Strip.R B) y) (hc : S.Covers y) :
    (S.chain G).IsRegularZero (S.tests T) (S.back y) := by
  have hz := S.back_mem hy.1 hc
  have hp := S.in_extension G (S.source.K_subset_P (Strip.Λ_gt S.size) hz)
  refine ⟨hz, ?_⟩
  rw [S.chain_system, fderiv_comp _ (G.system_diff T hp) (S.chart_diff _),
    Function.comp_apply, S.chart_back]
  exact ⟨hy.2.1, hy.2.2.comp (S.chart_fderiv_bijective _)⟩

theorem Strip.regular_counts (S : Strip A B) (G : Chain A l m B) (T : Tests ι m d)
    (F : Finset (ι → ℂ))
    (hf : ∀ z ∈ F, G.RegularOn T (Strip.R B) z ∧ S.Covers z) :
    RegularCounts (Fintype.card ι) (A.euler.card - 1) (growth B) d F.card := by
  classical
  have hz (z : ι → ℂ) (h : z ∈ F.image S.back) :
      (S.chain G).IsRegularZero (S.tests T) z := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    exact S.regular_back G T (hf y hy).1 (hf y hy).2
  have h := RegularCounts.mk (S.chain G) (S.tests T) (F.image S.back) hz
  rwa [S.source_card, Finset.card_image_of_injective _ S.back_injective] at h

omit [Fintype ι] [DecidableEq ι] in
theorem normalized_mem {i : ι} (hi : i ∈ A.euler) (hB : 2 ≤ B) {ρ : ℝ} (hρ : 0 < ρ)
    {z : ι → ℂ} (hz : z ∈ A.K (Strip.R B))
    (hlo : ρ * Real.exp (-1) ≤ ‖z i‖) (hhi : ‖z i‖ ≤ ρ) :
    z i / (ρ : ℂ) ∈ centers A i B ρ := by
  change Real.exp (-1) ≤ _ ∧ _ ≤ 1 ∧ _ ≤ 1 + 2 * margin B
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_div_cancel₀ _ hρ.ne']
  obtain ⟨hne, hin⟩ := hz.2 i hi
  exact ⟨(le_div_iff₀ hρ).mpr (by rwa [mul_comm]), (div_le_one hρ).mpr hhi,
    ((div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hin).trans
      (by unfold Strip.R; linarith [margin_pos hB])⟩

/-- Both ends of the strip may be included. The bound is uniform in
the scale and in all inner radii, including zero. -/
theorem Chain.individual_strip (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (hi : i ∈ A.euler) {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 + 2 * margin B)
    (F : Finset (ι → ℂ))
    (hf : ∀ z ∈ F, G.RegularOn T (Strip.R B) z ∧ ρ * Real.exp (-1) ≤ ‖z i‖ ∧ ‖z i‖ ≤ ρ)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (Fintype.card ι) (A.euler.card - 1) (growth B) d w) :
    (F.card : ℝ) ≤ (20 / Strip.β B) ^ 2 * w := by
  classical
  let C := centers A i B ρ
  obtain ⟨U, hU, hcover⟩ := AnnularCharts.strip_cover (A := C) G.format_ge (fun _ h => h.2.1)
  let E (y : C) : Strip A B := ⟨i, hi, G.format_ge, ρ, hρ, hρ', y, y.property⟩
  let part (y : C) := F.filter (E y).Covers
  have hin : F ⊆ U.biUnion part := by
    intro z hz
    obtain ⟨ha, hlo, hhi⟩ := hf z hz
    have hu := normalized_mem hi G.format_ge hρ ha.1 hlo hhi
    obtain ⟨y, hy, hdist⟩ := hcover ⟨_, hu⟩
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hz, hdist.le⟩⟩
  have hb (y : C) : ((part y).card : ℝ) ≤ w := by
    apply hchild (growth B) d _ (G.format_ge.trans (le_growth B))
      (G.dim_le.trans (le_growth B)) le_rfl le_rfl
    apply (E y).regular_counts G T
    intro z hz
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp hz
    exact ⟨(hf z ha).1, hc⟩
  calc
    (F.card : ℝ) ≤ ∑ y ∈ U, ((part y).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hin).trans Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ U, w := Finset.sum_le_sum fun y _ => hb y
    _ = U.card * w := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hU hw

end

end SharpLN.Annular
