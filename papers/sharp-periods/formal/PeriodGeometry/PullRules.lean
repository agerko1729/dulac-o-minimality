module

public import PeriodGeometry.Frame
public import PeriodGeometry.Local

@[expose] public section

/-!
# Directional pullback rules

A complex horizontal equation may be pulled back along a
holomorphic chart or a differentiable real parameter map.
The coordinate sums use the same matrices in both cases.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n k s r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differential (f : Space n → ℂ) (x v : Space n) :
    fderiv ℂ f x v = ∑ j, v j * direction j f x := by
  conv_lhs => rw [coordinates v,map_sum]
  simp only [map_smul,smul_eq_mul,direction]

theorem real_pull {x : E} {φ : E → Space n} (ha : DifferentiableAt ℝ φ x)
    {f : Space n → ℂ} (hf : DifferentiableAt ℂ f (φ x)) (v : E) :
    fderiv ℝ (fun y => f (φ y)) x v = ∑ j, (fderiv ℝ φ x v) j * direction j f (φ x) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).comp x ha.hasFDerivAt
  exact (congrArg (fun L : E →L[ℝ] ℂ => L v) hd.fderiv).trans (differential f _ _)

theorem direction_apply {x : Space k} {φ : Space k → Space n} (ha : DifferentiableAt ℂ φ x)
    (j : Fin k) (i : Fin n) : direction j (fun y => φ y i) x = direction j φ x i := by
  have hd := (ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp x ha.hasFDerivAt
  exact congrArg (fun L : Space k →L[ℂ] ℂ => L (Pi.single j 1)) hd.fderiv

theorem direction_pull {x : Space k} {φ : Space k → Space n} (ha : DifferentiableAt ℂ φ x)
    {f : Space n → ℂ} (hf : DifferentiableAt ℂ f (φ x)) (j : Fin k) :
    direction j (fun y => f (φ y)) x = ∑ i, direction j φ x i * direction i f (φ x) := by
  have hd := hf.hasFDerivAt.comp x ha.hasFDerivAt
  exact (congrArg (fun L : Space k →L[ℂ] ℂ => L (Pi.single j 1)) hd.fderiv).trans (differential f _ _)

def multiplier (s : ℕ) (j : Fin k) (x : Space k) := if j.val < s then x j else 1

theorem mixed_direction {x : Space k} {f : Space k → ℂ} (hf : DifferentiableAt ℂ f x) (j : Fin k) :
    mixed s f x j = multiplier s j x * direction j f x := by
  rw [mixed,(slice_deriv hf j).deriv]
  rfl

theorem mixed_analytic {x : Space k} {f : Space k → ℂ} (hf : AnalyticAt ℂ f x) (j : Fin k) :
    AnalyticAt ℂ (fun x => mixed s f x j) x := by
  have hm : AnalyticAt ℂ (multiplier s j) x := by
    unfold multiplier
    split
    · exact proj_analytic _ _
    · exact analyticAt_const
  apply (hm.mul (direction_analytic hf j)).congr
  filter_upwards [(isOpen_analyticAt ℂ f).mem_nhds hf] with y hy
  exact (mixed_direction hy.differentiableAt j).symm

theorem mixed_pull {x : Space k} {φ : Space k → Space n} (ha : DifferentiableAt ℂ φ x)
    {f : Space n → ℂ} (hf : DifferentiableAt ℂ f (φ x)) (j : Fin k) :
    mixed s (fun y => f (φ y)) x j =
      ∑ i, mixed s (fun y => φ y i) x j * direction i f (φ x) := by
  have hc : DifferentiableAt ℂ (fun y => f (φ y)) x := hf.comp x ha
  rw [mixed_direction hc,direction_pull ha hf,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mixed_direction (differentiableAt_pi.mp ha i),direction_apply ha,mul_assoc]

def combine (A : Fin n → Mat r) (v : Space n) : Mat r := ∑ i, v i • A i

theorem combine_apply (A : Fin n → Mat r) (v : Space n) (a b : Fin r) :
    combine A v a b = ∑ i, v i * A i a b := by simp [combine,Matrix.sum_apply]

theorem combine_act (A : Fin n → Mat r) (v : Space n) (X : Vector r) (a : Fin r) :
    (combine A v *ᵥ X) a = ∑ i, v i * (A i *ᵥ X) a := by
  simp only [combine,sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem combine_mul (A : Fin n → Mat r) (v : Space n) (M : Mat r) :
    combine A v * M = combine (fun i => A i * M) v := by
  simp only [combine, Finset.sum_mul, smul_mul_assoc]

theorem mul_combine (A : Fin n → Mat r) (v : Space n) (M : Mat r) :
    M * combine A v = combine (fun i => M * A i) v := by
  simp only [combine, Finset.mul_sum, mul_smul_comm]

end SharpPeriods.Horizontal