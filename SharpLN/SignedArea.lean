module

public import SharpLN.DensityIntegrals
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Signed sheets tested against a nonnegative bump

Each injective sheet is counted at most once. A uniform bound on
preimages bounds the signed pairing. Conversely any finite sample
for an open map gives a lower bound on the positive top pairing for
some smooth bump. No bound on the number of sheets is required.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open MeasureTheory Set FiberDescent
open scoped Topology ContDiff
open scoped NNReal ENNReal

noncomputable section

variable {X : Type*} {k : ℕ} {g : X → E k}

def Split.signed (p : Split g) (c : ℕ → ℝ) (w : E k → ℝ) : ℝ :=
  ∑' i, c i * ∫ y in p.target i, w y

theorem Split.signed_bound (p : Split g) (hp : ∀ i, MeasurableSet (p.target i))
    {V : ℕ} (hV : ∀ y, (g ⁻¹' {y}).encard ≤ V) (c : ℕ → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (w : E k → ℝ) (hw : Continuous w) (hk : HasCompactSupport w) (hn : 0 ≤ w) :
    |p.signed c w| ≤ V * ∫ y, w y := by
  have hi := hw.integrable_of_hasCompactSupport (μ := volume) hk
  have hb : 0 ≤ (V : ℝ) * ∫ y, w y := mul_nonneg (Nat.cast_nonneg _) (integral_nonneg hn)
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [← Real.norm_eq_abs, ofReal_norm, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  calc
    _ ≤ ∑' i, ‖c i * ∫ y in p.target i, w y‖ₑ := enorm_tsum_le_tsum_enorm
    _ ≤ ∑' i, ∫⁻ y in p.target i, ENNReal.ofReal (w y) := by
      apply ENNReal.tsum_le_tsum
      intro i
      have hm : ‖c i‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hc i)
      rw [enorm_mul]
      refine (mul_le_of_le_one_left zero_le hm).trans ?_
      rw [Real.enorm_of_nonneg (integral_nonneg hn)]
      exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hn)).le
    _ = ∫⁻ y, mass g y * ENNReal.ofReal (w y) :=
      (p.area hp _ hw.measurable.ennreal_ofReal).symm
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top V)]
      exact lintegral_mono fun y => mul_le_mul_left (ENat.toENNReal_le_natCast.mpr (hV y)) _

/-- A bound on the pairing suffices to bound every fiber. -/
theorem count_of_tests [TopologicalSpace X] [T2Space X] (hg : IsOpenMap g) (a : Atlas g)
    (ha : a.area ≠ ⊤) (N : ℕ)
    (ht : ∀ w : E k → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) w → HasCompactSupport w → 0 ≤ w →
      (∫ y, w y • (a.density ha).val y) ≤ N * ∫ y, w y) (y : E k) :
    (g ⁻¹' {y}).encard ≤ N := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨w, hs, hc, hd, hr, hy⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((isOpen_fiber_ge hg n).mem_nhds hn)
  have hw : 0 ≤ w := fun z => (hr (mem_range_self z)).1
  have hp : 0 < ∫ z, w z := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc hw (hy.trans_ne one_ne_zero)
  have hlow : (n : ℝ) * ∫ z, w z ≤ ∫ z, w z • (a.density ha).val z := by
    rw [← integral_const_mul]
    apply integral_mono_ae ((hd.continuous.integrable_of_hasCompactSupport hc).const_mul _)
      ((a.density ha).property.integrable_smul_left_of_hasCompactSupport hd.continuous hc)
    filter_upwards [a.ae_count ha] with z hz
    by_cases hz' : w z = 0
    · simp [hz']
    have he : (n : ℕ∞) ≤ (g ⁻¹' {z}).encard := hs (subset_closure hz')
    rw [← hz.1.cast_ncard_eq] at he
    rw [smul_eq_mul, mul_comm (n : ℝ), ← hz.2]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.cast_le.mp he)) (hw z)
  have hb := le_of_mul_le_mul_right (hlow.trans (ht w hd hc hw)) hp
  exact Nat.cast_le.mpr (Nat.cast_le.mp hb)

end
end SharpLN.Sheets
