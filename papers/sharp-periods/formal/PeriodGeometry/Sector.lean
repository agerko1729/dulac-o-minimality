module

public import PeriodGeometry.Polar
public import PeriodGeometry.Outputs

@[expose] public section

/-!
# Powers and logarithms of a complex coordinate on a sector

The sector logarithm uses the chosen argument. It need not coincide
with the principal branch. A shift by the integer pole order `t`
is absorbed in the real exponents, and the negative angular power
uses the conjugate of the unit phase.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Complex

namespace SharpPeriods.Boxes.Angles

open LogChart (Output)

variable {n m d s q B v : ℕ} (A : Angles n s q) (G : ComplexSystem n m s d B 8) (t : ℕ)

local notation "N" => n+n
local notation "M" => m+(s+q)

def logChart : LogChart N (M+M) s (polarLevel n m s q d B) q where
  tuple := A.polarTuple G
  axis := A.axis
  exponent l := A.frequency l - t

def radius (x : RealSpace N) (i : Fin s) := x ((A.radial i).castAdd n)

def angle (x : RealSpace N) (i : Fin s) :=
  A.center i + A.scale i * x ((A.radial i).natAdd n)

def sectorLog (x : RealSpace N) (i : Fin s) : ℂ :=
  (Real.log (A.radius x i) : ℂ) + I * A.angle x i

theorem radius_pos {x : RealSpace N} (hx : x ∈ realBox N s) (i : Fin s) :
    0 < A.radius x i := by
  simpa [radius, radial, i.isLt] using (hx ((A.radial i).castAdd n)).1

@[simp] theorem theta_real (x : RealSpace N) (i : Fin s) :
    A.theta i (liftReal x ((A.radial i).natAdd n)) = (A.angle x i : ℂ) := by
  simp only [theta, liftReal, angle, ofReal_add, ofReal_mul]

theorem coordinate (x : RealSpace N) (i : Fin s) :
    A.point (liftReal x) (A.radial i) = A.radius x i * Complex.exp (I * A.angle x i) := by
  have hi : (A.radial i).val < s := i.isLt
  simp only [point, plane, hi, ↓reduceDIte, phase, ofReal_one, mul_one]
  change (A.radius x i : ℂ) * Complex.exp (I * A.theta i _) = _
  rw [theta_real]

theorem exp_sectorLog {x : RealSpace N} (hx : x ∈ realBox N s) (i : Fin s) :
    Complex.exp (A.sectorLog x i) = A.point (liftReal x) (A.radial i) := by
  rw [sectorLog, exp_add, ← ofReal_exp, Real.exp_log (A.radius_pos hx i), coordinate]

local notation "chart" => (A.logChart G t)

theorem values_output (i : Fin M) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.values G (liftReal x) i) 1 := by
  have h (j : Fin (M+M)) := Output.coord (L := chart) (v := v) (LogChart.entry j)
  refine ((h (i.castAdd M)).add ((h (i.natAdd M)).scale I)).congr ?_
  intro y x _
  simp only [LogChart.data_entry, logChart, recover]

theorem system_output (i : Fin m) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => G.value (A.point (liftReal x)) i) 1 := by
  simpa only [values, Fin.append_left] using A.values_output G t (v := v) (i.castAdd (s+q))

theorem phase_output (l : Fin (s+q)) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.phases (liftReal x) l) 1 := by
  simpa only [values, Fin.append_right] using A.values_output G t (v := v) (l.natAdd m)

theorem point_output (j : Fin n) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.point (liftReal x) j) 2 := by
  have hu := Output.arg (L := chart) (v := v) (j.castAdd n)
  by_cases h : j.val < s
  · have hv := A.phase_output G t (v := v) ((⟨j.val, h⟩ : Fin s).castAdd q)
    refine (hu.mul hv).congr (fun y x hx => ?_)
    simp only [point, plane, h, ↓reduceDIte, phase_first]
    rfl
  · have hv := Output.arg (L := chart) (v := v) (j.natAdd n)
    refine ((hu.add (hv.scale I)).mono (by omega)).congr (fun y x hx => ?_)
    simp only [point, plane, h, ↓reduceDIte, liftReal]

theorem log_output (i : Fin s) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.sectorLog x i) 1 := by
  have hl := Output.coord (L := chart) (v := v) (LogChart.logarithm i)
  have hu := Output.arg (L := chart) (v := v) ((A.radial i).natAdd n)
  have hc := (Output.const (L := chart) (v := v) (A.center i)).mono (Nat.zero_le 1)
  refine (hl.add ((hc.add (hu.scale (A.scale i))).scale I)).congr ?_
  intro y x _
  simp only [sectorLog, angle, ofReal_add, ofReal_mul, LogChart.data_logarithm]
  rfl

/-- One term in the Jordan expansion after undoing the pole shift. -/
def monomial (x : RealSpace N) (l : Fin q) (u : ℕ) :=
  ((A.point (liftReal x) (A.radial (A.axis l)))⁻¹)^t *
    Complex.exp (A.frequency l * A.sectorLog x (A.axis l)) * A.sectorLog x (A.axis l)^u

private theorem separated (r θ a : ℝ) (hr : 0 < r) :
    ((Complex.exp ((Real.log r : ℂ) + I*θ))⁻¹)^t *
      Complex.exp (a * ((Real.log r : ℂ) + I*θ)) =
      (r ^ (a - (t : ℝ)) : ℝ) * Complex.exp (I*a*θ) * (star (Complex.exp (I*θ)))^t := by
  have he : star (Complex.exp (I*θ)) = Complex.exp (-(I*θ)) := by
    simp only [Complex.star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, neg_mul]
  rw [he, Real.rpow_def_of_pos hr, ofReal_exp, ← exp_neg, ← exp_nat_mul, ← exp_nat_mul,
    ← exp_add, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- The degree is independent of the denominator of the frequency,
which may even be irrational. -/
theorem monomial_output (l : Fin q) (u : ℕ) :
    (A.logChart G t).Output (fun (_ : RealSpace v) x => A.monomial t x l u) (2+t+u) := by
  have h := Output.coord (L := chart) (v := v) (LogChart.power l)
  have hf := A.phase_output G t (v := v) (l.natAdd s)
  have hj := (A.phase_output G t (v := v) ((A.axis l).castAdd q)).conj.pow t
  have hl := (A.log_output G t (v := v) (A.axis l)).pow u
  have H := (((h.mul hf).mul hj).mul hl)
  simp only [mul_one] at H
  refine H.congr fun y x hx => ?_
  simp only [LogChart.data_power, phase_extra, phase_first, phase, ofReal_one, mul_one, theta_real,
    monomial, ← A.exp_sectorLog hx]
  rw [sectorLog, separated t _ _ _ (A.radius_pos hx _)]
  rfl

end SharpPeriods.Boxes.Angles
