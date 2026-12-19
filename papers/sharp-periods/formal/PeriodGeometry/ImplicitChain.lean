module

public import PeriodGeometry.Raw
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
# The polynomial chain of an algebraic chart

Adjoin the reciprocal determinant of the Jacobian. Cramer's
rule expresses every ordinary derivative of the selected
coordinates by a polynomial in this one enlarged chain.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpPeriods.Horizontal SharpPeriods.Boxes Matrix MvPolynomial

namespace SharpPeriods.AlgebraicChart.Selector

variable {n m : ℕ} {U : Set (Space n)} (P : Selector n m U)

def detPoly := (jacobian P.equations).det

def determinant (x : Space n) := eval (P.value x) P.detPoly

theorem det_eq (x : Space n) : P.determinant x = (matrix P.equations (P.value x)).det :=
  (eval (P.value x)).map_det _

theorem det_ne {x : Space n} (hx : x ∈ U) : P.determinant x ≠ 0 := by
  rw [det_eq]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (P.nonsingular x hx))

theorem det_analytic {x : Space n} (hx : x ∈ U) : AnalyticAt ℂ P.determinant x :=
  (eval_analytic _ _).comp (P.analytic x hx)

def entries (x : Space n) : Space (m+1) := Fin.snoc (P.value x) (P.determinant x)⁻¹

theorem entries_analytic : AnalyticOnNhd ℂ P.entries U := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [entries,Fin.snoc_last]
    exact (P.det_analytic hx).inv (P.det_ne hx)
  · simp only [entries,Fin.snoc_castSucc]
    exact (Horizontal.proj_analytic j _).comp (P.analytic x hx)

def var (i : Fin m) : Fin (n+(m+1)) := i.castSucc.natAdd n

def reciprocal : CPoly (n+(m+1)) := X ((Fin.last m).natAdd n)

def ruleFirst (i : Fin m) (j : Fin n) : CPoly (n+(m+1)) :=
  reciprocal * ∑ t, rename var ((jacobian P.equations).adjugate i t) *
    rename (Fin.castAdd (m+1)) (pderiv j (P.target t))

def ruleLast (j : Fin n) : CPoly (n+(m+1)) :=
  -(reciprocal^2) * ∑ t, rename var (pderiv t P.detPoly) * P.ruleFirst t j

def arguments (x : Space n) := Fin.append x (P.entries x)

theorem eval_var (x : Space n) (q : CPoly m) : eval (P.arguments x) (rename var q) = eval (P.value x) q := by
  rw [eval_rename]
  have he : P.arguments x ∘ var = P.value x := by
    funext i
    simp only [arguments,Function.comp_apply,var,Fin.append_right,entries,Fin.snoc_castSucc]
  rw [he]

theorem eval_target (x : Space n) (q : CPoly n) :
    eval (P.arguments x) (rename (Fin.castAdd (m+1)) q) = eval x q := by
  rw [eval_rename]
  have he : P.arguments x ∘ Fin.castAdd (m+1) = x := funext fun _ => Fin.append_left _ _ _
  rw [he]

theorem eval_reciprocal (x : Space n) :
    eval (P.arguments x) reciprocal = (P.determinant x)⁻¹ := by
  simp only [reciprocal,arguments,eval_X,Fin.append_right,entries,Fin.snoc_last]

theorem first_derivative {x : Space n} (hx : x ∈ U) (i : Fin m) (j : Fin n) :
    direction j P.value x i = eval (P.arguments x) (P.ruleFirst i j) := by
  let M := matrix P.equations (P.value x)
  have ha (i t) : eval (P.value x) ((jacobian P.equations).adjugate i t) = M.adjugate i t :=
    congrArg (fun Q : Matrix (Fin m) (Fin m) ℂ => Q i t) ((eval (P.value x)).map_adjugate _)
  have he := congrArg (fun v => M.adjugate *ᵥ v) (P.differential hx j)
  change M.adjugate *ᵥ M *ᵥ _ = _ at he
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  have hd : P.determinant x * direction j P.value x i =
      ∑ t, M.adjugate i t * eval x (pderiv j (P.target t)) := by
    rw [det_eq]
    exact congrFun he i
  simp only [ruleFirst,map_mul,map_sum,eval_var,eval_target,eval_reciprocal,ha]
  rw [← hd,← mul_assoc,inv_mul_cancel₀ (P.det_ne hx),one_mul]

theorem last_derivative {x : Space n} (hx : x ∈ U) (j : Fin n) :
    direction j (fun w => (P.determinant w)⁻¹) x = eval (P.arguments x) (P.ruleLast j) := by
  have hdet := (P.det_analytic hx).differentiableAt
  have hd := (slice_deriv hdet j).inv (show P.determinant (Function.update x j (x j)) ≠ 0 by
    simpa using P.det_ne hx)
  rw [Function.update_eq_self] at hd
  have h := direction_eq_of_slice (hdet.inv (P.det_ne hx)) j hd
  have he : direction j P.determinant x =
      ∑ t, eval (P.value x) (pderiv t P.detPoly) * eval (P.arguments x) (P.ruleFirst t j) := by
    unfold determinant
    rw [direction_pull (P.analytic _ hx).differentiableAt (eval_analytic _ _).differentiableAt]
    apply Finset.sum_congr rfl
    intro t _
    rw [direction_eval,P.first_derivative hx,mul_comm]
  simp only [ruleLast,map_mul,map_neg,map_pow,map_sum,eval_var,eval_reciprocal,← he]
  change direction j (fun w => (P.determinant w)⁻¹) x = _ at h
  rw [h,inv_pow]
  ring

def chain : Chain n (m+1) U where
  value := P.entries
  analytic := P.entries_analytic
  rule := Fin.snoc P.ruleFirst P.ruleLast
  eqn x hx i j := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [entries,Fin.snoc_last]
      exact P.last_derivative hx j
    · simp only [entries,Fin.snoc_castSucc]
      rw [direction_apply (P.analytic x hx).differentiableAt]
      exact P.first_derivative hx k j

theorem bound {B : ℕ} (hx : ∀ x ∈ U, ∀ i, ‖P.value x i‖ ≤ B)
    (hd : ∀ x ∈ U, ‖(P.determinant x)⁻¹‖ ≤ B) :
    ∀ x ∈ U, ∀ i, ‖P.chain.value x i‖ ≤ B := by
  intro x h i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa only [chain,entries,Fin.snoc_last] using hd x h
  · simpa only [chain,entries,Fin.snoc_castSucc] using hx x h k

end SharpPeriods.AlgebraicChart.Selector