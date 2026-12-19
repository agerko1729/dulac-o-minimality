module

public import PeriodFlat.Data
public import PeriodGeometry.InteriorRational
public import PeriodGeometry.RealSystem

@[expose] public section

/-!
# Complexification of real rational data

Extend each coefficient through the canonical inclusion. The principal
open in the complex coefficient space has precisely the original
regular real locus as its inverse image.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set MvPolynomial Matrix

variable {n r : ℕ}

abbrev Data (n r : ℕ) := Flat.Data n (Fin r)

def extend (n : ℕ) : RPoly n →+* CPoly n := MvPolynomial.map Complex.ofRealHom

@[simp] theorem extend_degree (p : RPoly n) : (extend n p).totalDegree = p.totalDegree := by
  rw [extend, totalDegree, support_map_of_injective _ Complex.ofRealHom.injective]
  rfl

@[simp] theorem extend_deriv (j : Fin n) (p : RPoly n) :
    pderiv j (extend n p) = extend n (pderiv j p) := pderiv_map

def atComplex (x : Space n) : RPoly n →+* ℂ := (eval x).comp (extend n)

@[simp] theorem at_real (x : RealSpace n) (p : RPoly n) :
    atComplex (liftReal x) p = (eval x p : ℝ) := (map_eval Complex.ofRealHom x p).symm

def atMatrix (x : Space n) : Flat.Mat n (Fin r) →+* Matrix (Fin r) (Fin r) ℂ :=
  (atComplex x).mapMatrix

@[simp] theorem atMatrix_apply (x : Space n) (M : Flat.Mat n (Fin r)) (i j : Fin r) :
    atMatrix x M i j = atComplex x (M i j) := rfl

theorem atMatrix_scale (x : Space n) (p : RPoly n) (M : Flat.Mat n (Fin r)) :
    atMatrix x (p • M) = atComplex x p • atMatrix x M := by
  ext i j
  exact map_mul (atComplex x) p (M i j)

variable (D : Data n r)

def base : Set (Space n) := {z | atComplex z D.den ≠ 0}

theorem base_open : IsOpen (base D) :=
  isOpen_ne_fun (extend n D.den).continuous_eval continuous_const

@[simp] theorem base_real (x : RealSpace n) : liftReal x ∈ base D ↔ x ∈ D.regular := by
  simp only [base, Flat.Data.regular, mem_ofPred_eq, at_real, ne_eq, Complex.ofReal_eq_zero]

def rational : Horizontal.Interior.Rational n r :=
  fun i a b => ⟨extend n (D.num i a b), extend n D.den⟩

def left := (rational D).coefficient

theorem left_apply (j : Fin n) (z : Space n) (a b : Fin r) :
    left D j z a b = atComplex z (D.num j a b) / atComplex z D.den := rfl

theorem left_eq (j : Fin n) (z : Space n) :
    left D j z = (atComplex z D.den)⁻¹ • atMatrix z (D.num j) := by
  ext a b
  simp only [left_apply, Matrix.smul_apply, atMatrix_apply, smul_eq_mul, div_eq_inv_mul]

theorem holomorphic (j : Fin n) : Horizontal.HolMat (left D j) (base D) :=
  fun a b _ hz => (rational D j a b).analytic hz

end SharpPeriods.Bridge
