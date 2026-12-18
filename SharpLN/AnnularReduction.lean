module

public import SharpLN.AnnularRecursionBounds
public import SharpLN.StripGeometry
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From cut estimates to uniform polynomial counts

This joins the logarithmic-depth counting argument to the degree
induction. It isolates the remaining hypotheses for applying §4.5 to
actual samples of holomorphic zeros. In particular, the area estimate
and the two-cut winding bound must still be proved for those samples.
-/

set_option autoImplicit false

namespace SharpLN.AnnularRecursion

open MeasureTheory Set SharpLN.Strips

/-- Area admissible in a small strip. -/
noncomputable def threshold (B : ℕ) (q : ℝ) : ℝ :=
  margin B ^ 2 / (2 ^ 14 * (1 + q) ^ 4)

/-- A realization of a count after perturbation. The measure is
intended to be area in the augmented coordinates. Repeated samples
are allowed. All the data, in particular both radii, may depend on
the original sample and on the slicing bound. -/
inductive CutSample (n s B : ℕ) (N q w : ℝ) : Prop where
  | mk {k : ℕ} {X : Type} [MeasurableSpace X] (x : Fin k → X)
      (μ : Measure X) [IsFiniteMeasure μ] (σ : X → ℝ) {r R : ℝ}
      (hN : N ≤ k) (hr : 0 < r) (hrR : r ≤ R)
      (hm : Measurable σ) (hσ : ∀ y, 0 < σ y) (hx : ∀ i, r < σ (x i) ∧ σ (x i) ≤ R)
      (harea : μ.real (σ ⁻¹' Ioc r R) ≤ (n + s : ℕ) * Real.pi * (1 + 6 * margin B) ^ 2 * q)
      (hcuts : CutBounds μ (sampleMeasure x) (depth R σ) (Real.log R - Real.log r)
        (threshold B q) ((20 / (margin B / 10)) ^ 2 * w)
        ((100 / (margin B / 10)) ^ (2 * n) * w))

theorem CutSample.count {n s B : ℕ} {N q w : ℝ} (hs : s ≤ n) (hn : n ≤ B)
    (hB : 2 ≤ B) (hq : 1 ≤ q) (hw : 1 ≤ w) (hc : CutSample n s B N q w) :
    ∃ M W V : ℝ, 0 ≤ M ∧ M ≤ growth B * (1 + q) ^ 5 ∧
      W ≤ growth B * w ∧ V ≤ growth B * w ∧
      N ≤ (5 * M + 3) * W + (4 * M + 2) * V := by
  cases hc with
  | @mk k X inst x μ finite σ r R hN hr hrR hm hσ hx harea hcuts =>
    have hb := margin_pos hB
    have he : 0 < threshold B q := by unfold threshold; positivity
    let M := (n + s : ℕ) * Real.pi * (1 + 6 * margin B) ^ 2 * q / threshold B q
    let W := (20 / (margin B / 10)) ^ 2 * w
    let V := (100 / (margin B / 10)) ^ (2 * n) * w
    obtain ⟨hpack, hpack'⟩ := packing_allowances hn hB
    refine ⟨M, W, V, by unfold M; positivity, area_ratio hs hn hB (zero_le_one.trans hq),
      mul_le_mul_of_nonneg_right hpack (zero_le_one.trans hw),
      mul_le_mul_of_nonneg_right hpack' (zero_le_one.trans hw), ?_⟩
    have ha : μ.real (σ ⁻¹' Ioc r R) ≤ M * threshold B q := by
      dsimp only [M]
      rw [div_mul_cancel₀ _ he.ne']
      exact harea
    exact hN.trans (uniform_annular_sample_bound x hr hrR hm hσ hx he
      (by positivity) (by positivity) ha hcuts)

/-- Reductions still needed for a given counting problem. The chart
counts in `CutSample` match the grid estimates in `AnnularGrid`. -/
def CutReduction (C : Counts) : Prop :=
  ∀ n s B d N q w, 0 < s → s ≤ n → n ≤ B → 2 ≤ B → C n s B d N →
    1 ≤ q → 1 ≤ w →
    (∀ k ≤ s, k ≤ n - 1 → AtMost C (n - 1) k (growth B) d q) →
    AtMost C n (s - 1) (growth B) (2 * d) w →
    AtMost C (2 * n - 1) (s - 1) (growth B) (2 * d) w →
    CutSample n s B N q w

theorem estimates_of_cuts {C : Counts} {E₀ : ℕ → ℕ}
    (h₀ : ∀ n B d N, n ≤ B → 2 ≤ B → C n 0 B d N →
      ∃ b ≤ growth B, N ≤ ((d : ℝ) + 2) ^ E₀ b)
    (hcut : CutReduction C) : Estimates C E₀ where
  ordinary := h₀
  descend := by
    intro n s B d N q w hpos hs hn hB hN hq hw hslice hstrip hphase
    exact CutSample.count hs hn hB hq hw
      (hcut n s B d N q w hpos hs hn hB hN hq hw hslice hstrip hphase)

/-- Conditional quantitative reduction for Theorem 4.1. The exponent
is chosen before the count relation, so no lower bound on the inner
radii across problems or samples can enter it. -/
theorem uniform_bound_of_cuts {E₀ : ℕ → ℕ} (h : Primrec E₀) :
    ∃ E : ℕ → ℕ, Primrec E ∧ ∀ C : Counts,
      (∀ n B d N, n ≤ B → 2 ≤ B → C n 0 B d N →
        ∃ b ≤ growth B, N ≤ ((d : ℝ) + 2) ^ E₀ b) →
      CutReduction C →
      ∀ n s B d N, s ≤ n → n ≤ B → 2 ≤ B → C n s B d N → N ≤ ((d : ℝ) + 2) ^ E B := by
  obtain ⟨E, hE, hcount⟩ := uniform_bound h
  exact ⟨E, hE, fun C h₀ hcut => hcount C (estimates_of_cuts h₀ hcut)⟩

end SharpLN.AnnularRecursion
