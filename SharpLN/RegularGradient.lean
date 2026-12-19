module

public import SharpLN.LevelPersistence
public import SharpLN.LogNoetherian
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.FieldSimp

/-!
# A common regular perturbation

For a sequence of differentiable maps between spaces of the same
dimension, almost every target is regular for every map. Applying
this to scaled gradients allows linear perturbations along one
fixed direction at arbitrarily small scales.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Morse

open LN Set Function MeasureTheory Filter
open scoped Topology ContDiff

noncomputable section

variable {n : ℕ}
abbrev R (n : ℕ) := RealSpace n

def regular (U : Set (R n)) (g : R n → R n) (a : R n) : Set (R n) :=
  {x | x ∈ U ∧ g x = a ∧ Injective (fderiv ℝ g x)}

theorem regular_ae {U : Set (R n)} {g : R n → R n}
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) :
    ∀ᵐ a ∂(volume : Measure (R n)), ∀ x ∈ U, g x = a → x ∈ regular U g a := by
  let S := {x | x ∈ U ∧ ¬ Injective (fderiv ℝ g x)}
  have hz : volume (g '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hg x hx.1).hasFDerivAt.hasFDerivWithinAt)
    intro x hx
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun he => hx.2 (LinearMap.ker_eq_bot.mp he)
  have ha : ∀ᵐ a ∂(volume : Measure (R n)), a ∉ g '' S := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  filter_upwards [ha] with a ha x hx he
  exact ⟨hx, he, by by_contra! h; exact ha ⟨x, ⟨hx, h⟩, he⟩⟩

theorem common_value {U : Set (R n)} (g : ℕ → R n → R n)
    (hg : ∀ i x, x ∈ U → DifferentiableAt ℝ (g i) x) :
    ∃ a, ∀ i x, x ∈ U → g i x = a → x ∈ regular U (g i) a :=
  (ae_all_iff.mpr (fun i => regular_ae (hg i))).exists

/-- Entries of the differential in the standard basis. -/
def jet (f : R n → ℝ) (x : R n) : R n :=
  fun i => fderiv ℝ f x (Pi.single i 1)

def linear (a : R n) : R n →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

theorem linear_single (a : R n) (i : Fin n) : linear a (Pi.single i 1) = a i := by
  simp [linear, Pi.single_apply, mul_ite]

theorem jet_diff {f : R n → ℝ} {x : R n} (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ (jet f) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact differentiableAt_pi.mpr fun i =>
    (hd.differentiableAt (by simp)).clm_apply (differentiableAt_const _)

def tilt (f g : R n → ℝ) (t : ℝ) (x : R n) := (f x - t * g x) / t^2

theorem at_min {f g : R n → ℝ} {a x : R n} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ (tilt f g t) x)
    (hx : IsLocalMin (fun y => f y - t * (g y + t * linear a y)) x) :
    jet (tilt f g t) x = a := by
  have he (y : R n) : tilt f g t y - linear a y =
      (f y - t * (g y + t * linear a y)) / t^2 := by
    unfold tilt
    field_simp
    ring
  have hm : IsLocalMin (fun y => tilt f g t y - linear a y) x := by
    filter_upwards [hx] with y hy
    rw [he, he]
    exact div_le_div_of_nonneg_right hy (sq_nonneg t)
  have h := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (linear a).hasFDerivAt)
  have h' := sub_eq_zero.mp h
  ext i
  exact (congrArg (fun F : R n →L[ℝ] ℝ => F (Pi.single i 1)) h').trans (linear_single a i)

end
end SharpLN.Morse
