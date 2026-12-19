module

public import SharpLN.StripCounting
public import SharpLN.StripCuts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Samples in logarithmic depth

Identify points in a strip for the finite sample measure of
`SharpLN.Strips`. Distinct indices must give distinct regular
zeros. Only their selected coordinate modulus matters for depth.
-/

namespace SharpLN.Annular

open SharpLN.AnnularRecursion SharpLN.Strips MeasureTheory Set

noncomputable section

set_option autoImplicit false

/-- Both full strips and arbitrary shorter strips fit the same estimate. -/
theorem depth_bounds {r R a b : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hwidth : b ≤ a + 1) (h : Real.log R - Real.log r ∈ Ico a b) :
    R * Real.exp (-a) * Real.exp (-1) < r ∧ r ≤ R * Real.exp (-a) := by
  have hlo : Real.log R + -a + -1 < Real.log r := by linarith [h.2]
  have hhi : Real.log r ≤ Real.log R + -a := by linarith [h.1]
  constructor
  · simpa only [Real.exp_add, Real.exp_log hR, Real.exp_log hr] using Real.exp_lt_exp.mpr hlo
  · simpa only [Real.exp_add, Real.exp_log hR, Real.exp_log hr] using Real.exp_le_exp.mpr hhi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  {X : Type} [MeasurableSpace X] {k : ℕ}

/-- Count any unit-width interval of nonnegative depth. In particular
the estimate covers the last, possibly empty, fractional strip. -/
theorem Chain.strip_mass (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (hi : i ∈ A.euler) {R w : ℝ} (hR : 0 < R) (hR' : R ≤ 1 + 2 * margin B)
    (x : Fin k → X) (z : Fin k → ι → ℂ) (hinj : Function.Injective z)
    (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (σ : X → ℝ) (hm : Measurable σ) (hx : ∀ j, σ (x j) = ‖z j i‖)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (Fintype.card ι) (A.euler.card - 1) (growth B) d w)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ a + 1) :
    mass (sampleMeasure x) (depth R σ) a b ≤ (20 / Strip.β B) ^ 2 * w := by
  classical
  let u := x ⁻¹' (depth R σ ⁻¹' Ico a b)
  let f := (Set.toFinite u).toFinset
  have hd : Measurable (depth R σ) := measurable_const.sub hm.log
  have hmass : mass (sampleMeasure x) (depth R σ) a b = ((f.image z).card : ℝ) := by
    rw [mass, sampleMeasure_real _ (hd measurableSet_Ico),
      Finset.card_image_of_injective _ hinj]
    exact congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (Set.toFinite u))
  rw [hmass]
  let ρ := R * Real.exp (-a)
  have hρ : 0 < ρ := mul_pos hR (Real.exp_pos _)
  have hρ' : ρ ≤ 1 + 2 * margin B :=
    (mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans hR'
  refine G.individual_strip T i hi hρ hρ' (f.image z) ?_ hw hchild
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hdj : Real.log R - Real.log (σ (x j)) ∈ Ico a b :=
    (Set.toFinite u).mem_toFinset.mp hj
  rw [hx j] at hdj
  obtain ⟨hl, hu⟩ := depth_bounds (norm_pos_iff.mpr ((hz j).1.2 i hi).1) hR hb hdj
  exact ⟨hz j, hl.le, hu⟩

/-- Supply the two strip estimates in the energy-to-count reduction.
Only coarea, energy, regular cuts and the two-cut argument remain as
hypotheses here. -/
theorem Chain.sample_cut_bounds (G : Chain A l m B) (T : Tests ι m d)
    (i : ι) (hi : i ∈ A.euler) {R w : ℝ} (hR : 0 < R) (hR' : R ≤ 1 + 2 * margin B)
    (x : Fin k → X) (z : Fin k → ι → ℂ) (hinj : Function.Injective z)
    (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (σ : X → ℝ) (hm : Measurable σ) (hx : ∀ j, σ (x j) = ‖z j i‖)
    (hw : 0 ≤ w)
    (hchild : AtMost RegularCounts (Fintype.card ι) (A.euler.card - 1) (growth B) d w)
    {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} {ℓ : ℝ → ℝ} {good : ℝ → Prop}
    {L ε V q : ℝ} (hε : 0 < ε) (hq : 0 < q) (hL : 0 ≤ L)
    (henergy : ∀ j : ℕ, j < ⌊L⌋₊ → unitMass μ (depth R σ) j ≤ ε →
      CutEnergy μ (depth R σ) g ℓ good q j)
    (hpair : ∀ u v : ℝ, 0 < u → u + 1 < v → v < L → good u → good v →
      ℓ u ≤ 2 * Real.sqrt (2 * Real.pi * q * ε) →
      ℓ v ≤ 2 * Real.sqrt (2 * Real.pi * q * ε) →
      μ.real (depth R σ ⁻¹' Ioo u v) ≤ 2 * ε →
      (sampleMeasure x).real (depth R σ ⁻¹' Ioo u v) ≤ 2 * V) :
    CutBounds μ (sampleMeasure x) (depth R σ) L ε ((20 / Strip.β B) ^ 2 * w) V := by
  refine cutBounds_of_energy hε hq hL ?_ ?_ henergy hpair
  · intro j _
    exact G.strip_mass T i hi hR hR' x z hinj hz σ hm hx hw hchild (Nat.cast_nonneg j) le_rfl
  · exact G.strip_mass T i hi hR hR' x z hinj hz σ hm hx hw hchild
      (Nat.cast_nonneg _) (Nat.lt_floor_add_one L).le

end

end SharpLN.Annular
