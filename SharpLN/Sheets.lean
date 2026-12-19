module

public import SharpLN.Fibers
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Counting on a measurable partition into injective sheets

The images can overlap. Each occurrence of the same target point
counts once per sheet. The count is extended-valued even before
any finiteness estimate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set MeasureTheory Function Filter
open scoped ENNReal

variable {X Y : Type*}

noncomputable def mass (g : X → Y) (y : Y) : ℝ≥0∞ :=
  (g ⁻¹' {y}).encard

/-- An injection on each piece of an indexed partition. -/
structure Split (g : X → Y) where
  label : X → ℕ
  unique : ∀ x x', g x = g x' → label x = label x' → x = x'

namespace Split

variable {g : X → Y} (p : Split g)

def target (i : ℕ) : Set Y := g '' {x | p.label x = i}

theorem fiber_size (y : Y) :
    (g ⁻¹' {y}).encard = {i | y ∈ p.target i}.encard := by
  have hi : InjOn p.label (g ⁻¹' {y}) := fun x hx x' hx' h =>
    p.unique x x' (hx.trans hx'.symm) h
  have he : p.label '' (g ⁻¹' {y}) = {i | y ∈ p.target i} := by
    ext i
    constructor
    · rintro ⟨x, hy, hi⟩
      exact ⟨x, hi, hy⟩
    · rintro ⟨x, hi, hy⟩
      exact ⟨x, hy, hi⟩
  rw [← he, hi.encard_image]

theorem mass_eq_tsum (y : Y) :
    mass g y = ∑' i, (p.target i).indicator (fun _ => (1 : ℝ≥0∞)) y := by
  classical
  rw [mass, p.fiber_size, ← ENNReal.tsum_set_one,
    tsum_subtype {i | y ∈ p.target i} (fun _ : ℕ => (1 : ℝ≥0∞))]
  apply tsum_congr
  intro i
  by_cases h : y ∈ p.target i <;> simp [h]

variable [MeasurableSpace Y] {μ : Measure Y}

theorem measurable_mass (hp : ∀ i, MeasurableSet (p.target i)) :
    Measurable (mass g) := by
  rw [funext p.mass_eq_tsum]
  exact Measurable.tsum fun i => measurable_const.indicator (hp i)

theorem area (hp : ∀ i, MeasurableSet (p.target i)) (w : Y → ℝ≥0∞)
    (hw : Measurable w) :
    ∫⁻ y, mass g y * w y ∂μ = ∑' i, ∫⁻ y in p.target i, w y ∂μ := by
  classical
  have he (y : Y) : mass g y * w y = ∑' i, (p.target i).indicator w y := by
    rw [p.mass_eq_tsum, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro i
    by_cases h : y ∈ p.target i <;> simp [h]
  simp_rw [he]
  rw [lintegral_tsum fun i => (hw.indicator (hp i)).aemeasurable]
  exact tsum_congr fun i => lintegral_indicator (hp i) w

theorem unweighted (hp : ∀ i, MeasurableSet (p.target i)) :
    ∫⁻ y, mass g y ∂μ = ∑' i, μ (p.target i) := by
  simpa using p.area (μ := μ) hp (fun _ => 1) measurable_const

end Split
end SharpLN.Sheets
