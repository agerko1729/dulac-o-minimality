module

public import PeriodGeometry.Reflection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Coordinates on products of sectors and discs

The first block records radii and Cartesian real parts. The second
block records rescaled angles and Cartesian imaginary parts. Angular
centers are arbitrary real constants. Scales and frequencies have
absolute value at most one. This includes the eight sectors in §3.7.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Complex

namespace SharpPeriods.Boxes

variable {n s q : ℕ}

/-- One circular phase on each positive axis, and optionally several
phases with smaller frequencies on the same axis. -/
structure Angles (n s q : ℕ) where
  axes : s ≤ n
  center : Fin s → ℝ
  scale : Fin s → ℝ
  scale_bound : ∀ i, |scale i| ≤ 1
  axis : Fin q → Fin s
  frequency : Fin q → ℝ
  frequency_bound : ∀ j, |frequency j| ≤ 1

namespace Angles

variable (A : Angles n s q)

def radial (i : Fin s) : Fin n := Fin.castLE A.axes i

def theta (i : Fin s) (v : ℂ) := (A.center i : ℂ) + A.scale i * v

def phase (i : Fin s) (α : ℝ) (v : ℂ) := Complex.exp (I * α * A.theta i v)

def plane (j : Fin n) (u v : ℂ) :=
  if h : j.val < s then u * A.phase ⟨j.val, h⟩ 1 v else u + I * v

def point (z : Space (n+n)) (j : Fin n) := A.plane j (z (j.castAdd n)) (z (j.natAdd n))

def slot (l : Fin (s+q)) : Fin s := Fin.append id A.axis l

def freq (l : Fin (s+q)) : ℝ := Fin.append (fun _ => 1) A.frequency l

theorem freq_bound (l : Fin (s+q)) : |A.freq l| ≤ 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l <;> simp [freq, A.frequency_bound]

def phases (z : Space (n+n)) (l : Fin (s+q)) :=
  A.phase (A.slot l) (A.freq l) (z ((A.radial (A.slot l)).natAdd n))

@[simp] theorem phase_first (z : Space (n+n)) (i : Fin s) :
    A.phases z (i.castAdd q) = A.phase i 1 (z ((A.radial i).natAdd n)) := by
  simp [phases, slot, freq]

@[simp] theorem phase_extra (z : Space (n+n)) (l : Fin q) :
    A.phases z (l.natAdd s) =
      A.phase (A.axis l) (A.frequency l) (z ((A.radial (A.axis l)).natAdd n)) := by
  simp [phases, slot, freq]

theorem phase_analytic (i : Fin s) (α : ℝ) (v : ℂ) : AnalyticAt ℂ (A.phase i α) v := by
  unfold phase theta
  fun_prop

theorem phases_analytic (z : Space (n+n)) (l : Fin (s+q)) :
    AnalyticAt ℂ (fun w => A.phases w l) z :=
  (A.phase_analytic ..).comp ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt z)

theorem point_analytic (z : Space (n+n)) : AnalyticAt ℂ A.point z := by
  apply AnalyticAt.pi
  intro j
  have h (i : Fin (n+n)) : AnalyticAt ℂ (fun w : Space (n+n) => w i) z :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt z
  unfold point plane
  split
  · exact (h _).mul ((A.phase_analytic ..).comp (h _))
  · exact (h _).add (analyticAt_const.mul (h _))

private theorem exp_radius : Real.exp (3/2) < 16/3 := by
  have h : Real.exp (3/2)^2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have hk : Real.exp 1 ^ 3 ≤ (3 : ℝ)^3 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3
  nlinarith [Real.exp_pos (3/2)]

theorem phase_bound (i : Fin s) {α : ℝ} (ha : |α| ≤ 1) {v : ℂ} (hv : ‖v‖ < 3/2) :
    ‖A.phase i α v‖ < 16/3 := by
  have hi : |v.im| ≤ 3/2 := (abs_im_le_norm _).trans hv.le
  have h : (I * α * A.theta i v).re = -(α * A.scale i * v.im) := by
    simp [theta, mul_re, mul_im, mul_assoc]
  unfold phase
  rw [norm_exp, h]
  refine (Real.exp_le_exp.mpr ?_).trans_lt exp_radius
  calc
    _ ≤ |α * A.scale i * v.im| := neg_le_abs _
    _ = |α| * |A.scale i| * |v.im| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * 1 * (3/2) := by gcongr; exact A.scale_bound i
    _ = _ := by ring

theorem phases_bound {z : Space (n+n)} (hz : z ∈ polydisc (n+n) (3/2)) (l : Fin (s+q)) :
    ‖A.phases z l‖ < 8 :=
  (A.phase_bound _ (A.freq_bound l) (hz _)).trans (by norm_num)

theorem point_mem {z : Space (n+n)} (hz : z ∈ polydisc (n+n) (3/2)) :
    A.point z ∈ polydisc n 8 := by
  intro j
  have hu := hz (j.castAdd n)
  have hv := hz (j.natAdd n)
  unfold point plane
  split
  next h =>
    rw [norm_mul]
    have hφ := A.phase_bound ⟨j.val, h⟩ (α := 1) (by norm_num) hv
    calc
      _ ≤ (3/2) * ‖A.phase ⟨j.val, h⟩ 1 (z (j.natAdd n))‖ :=
        mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)
      _ < 8 := by linarith
  next =>
    refine (norm_add_le ..).trans_lt ?_
    rw [norm_mul, norm_I, one_mul]
    linarith

end Angles

end SharpPeriods.Boxes
