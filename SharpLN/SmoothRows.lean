module

public import SharpLN.SmoothTangent
public import SharpLN.OrdinaryBundle
public import SharpLN.CoordinateMinors
import SharpLN.RootTest
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Stacking the equations and the projected matrix rows

A square matrix tests invertibility of the completed level
coordinates. The degree of its determinant is at most the
ambient dimension times the common degree budget.
-/

namespace SharpLN.SmoothSA

open FiberDescent Minors Function Ordinary
open scoped Matrix ContDiff

noncomputable section

set_option autoImplicit false

variable {m q r k D : ℕ}

def level (p : Fin r → Pol m) : E m → Space r := equations p ∘ coords

theorem level_smooth (p : Fin r → Pol m) : ContDiff ℝ ω (level p) :=
  (smooth_equations p).comp (EuclideanSpace.equiv (Fin m) ℝ).contDiff

theorem level_deriv (p : Fin r → Pol m) (x v : E m) :
    fderiv ℝ (level p) x v = fderiv ℝ (equations p) (coords x) (coords v) :=
  DFunLike.congr_fun (((smooth_equations p).differentiable (by simp) _).hasFDerivAt.comp x
    (EuclideanSpace.equiv (Fin m) ℝ).hasFDerivAt).fderiv v

abbrev Keys (r k : ℕ) := Fin r ⊕ Fin k

variable (e : Keys r k ≃ Fin m) (p : Fin r → Pol m) (P : Bundle m q) (s : Fin k → Fin q)

def stack : Matrix (Keys r k) (Keys r k) (Pol m) := fun i j =>
  Sum.elim (fun u => MvPolynomial.pderiv (e j) (p u)) (fun u => P (s u) (e j)) i

def square (x : E m) := (stack e p P s).map (MvPolynomial.eval (coords x))

def minor := (stack e p P s).det

theorem minor_degree (hp : ∀ i, (p i).totalDegree ≤ D) (hP : ∀ i j, (P i j).totalDegree ≤ D) :
    (minor e p P s).totalDegree ≤ m*D := by
  have h : Fintype.card (Keys r k) = m := (Fintype.card_congr e).trans (Fintype.card_fin _)
  refine (Delineation.det_degree _ (L := D) ?_).trans_eq (congrArg (· * D) h)
  rintro (i | i) j
  · exact (PathPolynomial.partial_degree _ _).trans (hp _)
  · exact hP _ _

theorem minor_eval (x : E m) : MvPolynomial.eval (coords x) (minor e p P s) = (square e p P s x).det :=
  RingHom.map_det _ _

def encode (v : E m) := coords v ∘ e

def join (w : Space r × E k) : Keys r k → ℝ := Sum.elim w.1 (coords w.2)

theorem encode_bijective : Bijective (encode e) := by
  constructor
  · intro v w h
    ext i
    simpa [encode,coords] using congrFun h (e.symm i)
  · intro v
    refine ⟨(EuclideanSpace.equiv (Fin m) ℝ).symm (v ∘ e.symm), ?_⟩
    ext i
    change v (e.symm (e i)) = v i
    simp

theorem join_injective : Injective (join (r := r) (k := k)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrFun h (.inl i)) (by ext i; exact congrFun h (.inr i))

def completeD (x : E m) := (fderiv ℝ (level p) x).prod ((projection s).comp (evaluate P x))

def row (x : E m) (i : Fin q) (j : Keys r k) := MvPolynomial.eval (coords x) (P i (e j))

theorem row_apply (x v : E m) (i : Fin q) :
    row e P x i ⬝ᵥ encode e v = evaluate P x v i := by
  rw [evaluate_apply, ← Equiv.sum_comp e]
  rfl

theorem square_apply (x v : E m) :
    (square e p P s x).mulVec (encode e v) = join (completeD p P s x v) := by
  funext i
  rcases i with i | i
  · change _ = fderiv ℝ (level p) x v i
    rw [level_deriv, deriv_equations, gradient_apply, ← Equiv.sum_comp e]
    rfl
  · exact row_apply e P x v (s i)

theorem complete_iff (x : E m) : Injective (completeD p P s x) ↔ (square e p P s x).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h v w h'
    obtain ⟨v,rfl⟩ := (encode_bijective e).2 v
    obtain ⟨w,rfl⟩ := (encode_bijective e).2 w
    simp only [square_apply] at h'
    exact congrArg (encode e) (h (join_injective h'))
  · intro h v w h'
    apply (encode_bijective e).1
    apply h
    rw [square_apply,square_apply,h']

theorem selected_injective {x : E m} (h : (square e p P s x).det ≠ 0) : Injective s := by
  intro i j he
  by_contra hij
  apply h
  refine Matrix.det_zero_of_row_eq (show Sum.inr i ≠ (.inr j : Keys r k) by simpa using hij) ?_
  change row e P x (s i) = row e P x (s j)
  rw [he]

theorem replace_row (x : E m) (j : Fin k) (i : Fin q) :
    (square e p P s x).updateRow (.inr j) (row e P x i) = square e p P (update s j i) x := by
  ext u v
  rcases u with u | u
  · rw [Matrix.updateRow_ne (by simp)]
    rfl
  · by_cases h : u = j
    · subst u
      rw [Matrix.updateRow_self]
      simp [row,square,stack]
    · rw [Matrix.updateRow_ne (by simpa using h)]
      simp [h,square,stack]

end
end SharpLN.SmoothSA
