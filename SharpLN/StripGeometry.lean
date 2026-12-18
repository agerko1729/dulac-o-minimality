module

public import SharpLN.Strips
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Half-open strips in logarithmic depth

A measurable real coordinate on any measure space suffices. The intended
coordinate is the depth from the outer circle in §4.2. One finite measure
records area, the other records counts or sums of local multiplicities.
Half-open intervals make additivity exact even on a strip of constant depth.
-/

@[expose] public section

noncomputable section

namespace SharpLN.Strips

open MeasureTheory Set

set_option autoImplicit false

variable {X : Type*} [MeasurableSpace X] {t : X → ℝ}

/-- Mass at depths between `a` (included) and `b` (excluded). -/
def mass (μ : Measure X) (t : X → ℝ) (a b : ℝ) : ℝ :=
  μ.real (t ⁻¹' Ico a b)

/-- A full strip has unit depth. -/
def unitMass (μ : Measure X) (t : X → ℝ) (i : ℕ) : ℝ :=
  mass μ t i (i + 1)

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem mass_split (ht : Measurable t) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    mass μ t a c = mass μ t a b + mass μ t b c := by
  have hd : Disjoint (t ⁻¹' Ico a b) (t ⁻¹' Ico b c) := by
    exact disjoint_left.mpr fun _ hx hy => (not_le_of_gt hx.2) hy.1
  unfold mass
  rw [← Ico_union_Ico_eq_Ico hab hbc, preimage_union]
  exact measureReal_union hd (ht measurableSet_Ico)

theorem sum_unitMass (ht : Measurable t) (i k : ℕ) :
    total (unitMass μ t) (List.range' i k) = mass μ t i (i + k) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
      rw [List.range'_1_concat, total_append, total_cons, total_nil, add_zero, ih]
      simp only [unitMass, Nat.cast_add, Nat.cast_succ, ← add_assoc]
      exact (mass_split μ ht (le_add_of_nonneg_right (Nat.cast_nonneg k))
        (le_add_of_nonneg_right zero_le_one)).symm

private theorem infix_range {xs : List ℕ} {n : ℕ} (h : xs.IsInfix (List.range n)) :
    ∃ i, i + xs.length ≤ n ∧ xs = List.range' i xs.length := by
  obtain ⟨ys, zs, hh⟩ := h
  have hl := congrArg List.length hh
  simp only [List.length_append, List.length_range] at hl
  refine ⟨ys.length, by omega, ?_⟩
  have he := congrArg (fun ls : List ℕ => (ls.drop ys.length).take xs.length) hh
  simpa [List.append_assoc, List.range_eq_range', List.drop_range',
    List.take_range'_of_length_ge (show xs.length ≤ n - ys.length by omega)] using he

private theorem infix_middle {a b n : ℕ} {mid : List ℕ}
    (h : (a :: (mid ++ [b])).IsInfix (List.range n)) :
    b < n ∧ b = a + 1 + mid.length ∧
      a :: (mid ++ [b]) = List.range' a (mid.length + 2) ∧
      mid = List.range' (a + 1) mid.length := by
  obtain ⟨i, hn, he⟩ := infix_range h
  simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at he hn
  have hh := he
  rw [List.range'_succ, List.cons.injEq] at hh
  obtain ⟨rfl, hh⟩ := hh
  rw [List.range'_1_concat] at hh
  obtain ⟨hm, hb⟩ := List.append_inj hh (by simp)
  have : b = a + 1 + mid.length := by simpa using hb
  exact ⟨by omega, this, he, hm⟩

variable {μ} {ν : Measure X} [IsFiniteMeasure ν] {ε W V L : ℝ}

/-- Inputs to the counting step. The last strip may be empty. For each run
that needs the two-cut argument, the count bound is on the *open* region
between cuts chosen in the two end strips. -/
structure CutBounds (μ ν : Measure X) (t : X → ℝ) (L ε W V : ℝ) : Prop where
  full : ∀ i : ℕ, i < ⌊L⌋₊ → unitMass ν t i ≤ W
  last : mass ν t ⌊L⌋₊ L ≤ W
  cuts : ∀ a b : ℕ, a + 1 < b → b < ⌊L⌋₊ →
    (∀ i : ℕ, a ≤ i → i ≤ b → unitMass μ t i ≤ ε) →
    mass μ t a (b + 1) ≤ 2 * ε →
    ∃ u ∈ Ico (a : ℝ) (a + 1), ∃ v ∈ Ico (b : ℝ) (b + 1),
      ν.real (t ⁻¹' Ioo u v) ≤ 2 * V

theorem CutBounds.localBounds (ht : Measurable t) (h : CutBounds μ ν t L ε W V) :
    LocalBounds (unitMass μ t) (unitMass ν t) ε W V (List.range ⌊L⌋₊) := by
  refine ⟨fun i hi => h.full i (List.mem_range.mp hi), ?_⟩
  intro a b mid hne hi hs
  obtain ⟨hbn, hb, he, hm⟩ := infix_middle hi
  have hab : a + 1 < b := by
    have := List.length_pos_iff.mpr hne
    omega
  have hbr : (b : ℝ) = (a : ℝ) + 1 + mid.length := by exact_mod_cast hb
  have hw : ∀ i : ℕ, a ≤ i → i ≤ b → unitMass μ t i ≤ ε := by
    intro i hail hibr
    refine (hs.1 i ?_).2
    rw [he, List.mem_range']
    exact ⟨i - a, by omega, by omega⟩
  have hgroup : mass μ t a (b + 1) ≤ 2 * ε := by
    have hg := hs.2
    rw [he, sum_unitMass μ ht] at hg
    have eqn : (a : ℝ) + (↑(mid.length + 2) : ℝ) = (b : ℝ) + 1 := by
      push_cast
      linarith
    rwa [eqn] at hg
  obtain ⟨u, hu, v, hv, huv⟩ := h.cuts a b hab hbn hw hgroup
  have hsub : t ⁻¹' Ico ((a : ℝ) + 1) b ⊆ t ⁻¹' Ioo u v :=
    fun _ hx => ⟨hu.2.trans_le hx.1, hx.2.trans_le hv.1⟩
  calc
    total (unitMass ν t) mid = mass ν t ((a : ℝ) + 1) b := by
      calc
        _ = total (unitMass ν t) (List.range' (a + 1) mid.length) := congrArg _ hm
        _ = _ := by rw [sum_unitMass ν ht, Nat.cast_add, Nat.cast_one, ← hbr]
    _ ≤ ν.real (t ⁻¹' Ioo u v) := measureReal_mono hsub
    _ ≤ 2 * V := huv

/-- Geometric form of the grouping estimate. The width `L` can be any
nonnegative real number. The area budget and local counting estimates are
the only hypotheses on the two measures. -/
theorem uniform_mass_bound (ht : Measurable t) (hL : 0 ≤ L)
    (hε : 0 < ε) (hW : 0 ≤ W) (hV : 0 ≤ V)
    {M : ℝ} (hM : mass μ t 0 L ≤ M * ε) (h : CutBounds μ ν t L ε W V) :
    mass ν t 0 L ≤ (5 * M + 3) * W + (4 * M + 2) * V := by
  have hfl := Nat.floor_le hL
  have h0 : 0 ≤ (⌊L⌋₊ : ℝ) := Nat.cast_nonneg _
  have summed (ρ : Measure X) [IsFiniteMeasure ρ] :
      total (unitMass ρ t) (List.range ⌊L⌋₊) + mass ρ t ⌊L⌋₊ L = mass ρ t 0 L := by
    rw [List.range_eq_range', sum_unitMass ρ ht, Nat.cast_zero, zero_add,
      mass_split ρ ht h0 hfl]
  have ha : total (unitMass μ t) (List.range ⌊L⌋₊) ≤ M * ε := by
    have hz : 0 ≤ mass μ t ⌊L⌋₊ L := measureReal_nonneg
    linarith [summed μ]
  rw [← summed ν]
  exact uniform_strip_bound _ hε (fun _ _ => measureReal_nonneg) ha hW hV h.last
    (h.localBounds ht)

/-- Logarithmic depth from the outer radius `R`. Use the modulus of the
Euler coordinate for `σ`. -/
def depth (R : ℝ) (σ : X → ℝ) (x : X) : ℝ := Real.log R - Real.log (σ x)

variable {σ : X → ℝ} {r R : ℝ}

omit [MeasurableSpace X] in
theorem annular_region (hr : 0 < r) (hR : 0 < R) (hσ : ∀ x, 0 < σ x) :
    depth R σ ⁻¹' Ico 0 (Real.log R - Real.log r) = σ ⁻¹' Ioc r R := by
  ext x
  change 0 ≤ Real.log R - Real.log (σ x) ∧
    Real.log R - Real.log (σ x) < Real.log R - Real.log r ↔ r < σ x ∧ σ x ≤ R
  rw [sub_nonneg, sub_lt_sub_iff_left,
    Real.log_le_log_iff (hσ x) hR, Real.log_lt_log_iff hr (hσ x)]
  exact and_comm

/-- Half-open annular form of §4.2. The ratio of the two radii need not
be bounded. This step uses the area and cut estimates as inputs. -/
theorem uniform_annular_mass_bound (hr : 0 < r) (hrR : r ≤ R)
    (hm : Measurable σ) (hσ : ∀ x, 0 < σ x) (hε : 0 < ε) (hW : 0 ≤ W) (hV : 0 ≤ V)
    {M : ℝ} (hM : μ.real (σ ⁻¹' Ioc r R) ≤ M * ε)
    (h : CutBounds μ ν (depth R σ) (Real.log R - Real.log r) ε W V) :
    ν.real (σ ⁻¹' Ioc r R) ≤ (5 * M + 3) * W + (4 * M + 2) * V := by
  have hR : 0 < R := hr.trans_le hrR
  have ht : Measurable (depth R σ) := measurable_const.sub hm.log
  have hL : 0 ≤ Real.log R - Real.log r :=
    sub_nonneg.mpr ((Real.log_le_log_iff hr hR).mpr hrR)
  rw [← annular_region hr hR hσ] at hM ⊢
  exact uniform_mass_bound ht hL hε hW hV hM h

variable {k : ℕ}

/-- Count a finite sample. Repetitions contribute with multiplicity. -/
def sampleMeasure (x : Fin k → X) : Measure X := Measure.count.map x

instance (x : Fin k → X) : IsFiniteMeasure (sampleMeasure x) :=
  Measure.isFiniteMeasure_map _ _

theorem sampleMeasure_real (x : Fin k → X) {s : Set X} (hs : MeasurableSet s) :
    (sampleMeasure x).real s = (x ⁻¹' s).ncard := by
  unfold sampleMeasure Measure.real
  rw [Measure.map_apply (measurable_of_countable x) hs,
    Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_natCast,
    Set.ncard_eq_toFinset_card]

/-- Count an arbitrary finite sample in the half-open annulus. No positive
minimum radius common to different samples is required. -/
theorem uniform_annular_sample_bound (x : Fin k → X)
    (hr : 0 < r) (hrR : r ≤ R) (hm : Measurable σ) (hσ : ∀ y, 0 < σ y)
    (hx : ∀ i, r < σ (x i) ∧ σ (x i) ≤ R)
    (hε : 0 < ε) (hW : 0 ≤ W) (hV : 0 ≤ V)
    {M : ℝ} (hM : μ.real (σ ⁻¹' Ioc r R) ≤ M * ε)
    (h : CutBounds μ (sampleMeasure x) (depth R σ) (Real.log R - Real.log r) ε W V) :
    (k : ℝ) ≤ (5 * M + 3) * W + (4 * M + 2) * V := by
  have hb := uniform_annular_mass_bound hr hrR hm hσ hε hW hV hM h
  have hall : x ⁻¹' (σ ⁻¹' Ioc r R) = univ := eq_univ_of_forall hx
  rwa [sampleMeasure_real x (hm measurableSet_Ioc), hall, ncard_univ, Nat.card_fin] at hb

end SharpLN.Strips
