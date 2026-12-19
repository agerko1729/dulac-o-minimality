module

public import PeriodCycles.Integral

@[expose] public section

/-!
# Complex affine space in real and imaginary coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {m n : ℕ}

abbrev CSpace (m : ℕ) := Fin m → ℂ
abbrev Space (m : ℕ) := RealSpace (m+m)
abbrev CPoly (m : ℕ) := MvPolynomial (Fin m) ℂ

def extendReal (x : RealSpace m) : CSpace m := fun i => (x i : ℂ)
def read (x : Space m) : CSpace m := fun i => ⟨initial x i,suffix x i⟩
def write (y : CSpace m) : Space m := Fin.append (fun i => (y i).re) (fun i => (y i).im)

@[simp] theorem read_write (y : CSpace m) : read (write y) = y := by
  funext i
  rw [read,write,initial_append,suffix_append]

@[simp] theorem write_read (x : Space m) : write (read x) = x := append_split x

def real (x : RealSpace m) : Space m := write (extendReal x)

theorem real_eq (x : RealSpace m) : real x = Fin.append x 0 := rfl

@[simp] theorem read_real (x : RealSpace m) : read (real x) = extendReal x := read_write _

def decode (m : ℕ) : Space m →L[ℝ] CSpace m := LinearMap.toContinuousLinearMap {
  toFun := read
  map_add' := fun x y => by funext i; rfl
  map_smul' := fun c x => by funext i; apply Complex.ext <;> simp [read] <;> rfl
}

theorem read_continuous (m : ℕ) : Continuous (read : Space m → CSpace m) := (decode m).continuous

theorem write_continuous (m : ℕ) : Continuous (write : CSpace m → Space m) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simp only [write,Fin.append_left]; exact Complex.continuous_re.comp (continuous_apply i : Continuous (fun y : CSpace m => y i))
  | right i => simp only [write,Fin.append_right]; exact Complex.continuous_im.comp (continuous_apply i : Continuous (fun y : CSpace m => y i))

theorem extendReal_continuous (m : ℕ) : Continuous (extendReal : RealSpace m → CSpace m) :=
  continuous_pi (fun i => Complex.continuous_ofReal.comp (continuous_apply i))

theorem real_continuous (m : ℕ) : Continuous (real : RealSpace m → Space m) :=
  (write_continuous m).comp (extendReal_continuous m)

theorem append_real (x : RealSpace n) (y : RealSpace m) :
    Fin.append (extendReal x) (extendReal y) = extendReal (Fin.append x y) := by
  funext i
  induction i using Fin.addCases <;> simp [extendReal]
end SharpPeriods.Sphere
