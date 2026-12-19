module

public import SharpLN.PhaseCharts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Normalized differential rules on a phase chart

In each variable of the cut only one target coordinate changes.
The two substitutions have the same radial Euler operators.
The angle and Cartesian derivatives carry the disc scale.
-/

namespace SharpLN.Annular.Phase

open Strip (β)

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {B : ℕ} {i : ι}
  (S : Phase A B i)

def row : CutVar i → ι := Sum.elim id Subtype.val

def factor (A : Product ι) (B : ℕ) (p : Bool) : CutVar i → ℂ
  | .inl j => if j ∈ A.euler then signI p * β B else (β B : ℂ)
  | .inr j => if j.val ∈ A.euler then 1 else signI p * β B

private theorem U_update_of_ne (z : CutVar i → ℂ) (k : CutVar i) (t : ℂ) (j : ι)
    (h : .inl j ≠ k) : S.U (Function.update z k t) j = S.U z j := by
  simp only [U, Function.update_of_ne h]

private theorem V_update_left (z : CutVar i → ℂ) (k : ι) (t : ℂ) (j : ι) :
    S.V (Function.update z (.inl k) t) j = S.V z j := by
  unfold V
  split
  · rfl
  · simp

private theorem V_update_of_ne (z : CutVar i → ℂ) (k : Rest i) (t : ℂ) (j : ι)
    (h : j ≠ k.val) : S.V (Function.update z (.inr k) t) j = S.V z j := by
  unfold V
  split
  · rfl
  · rename_i hi
    have he : (Sum.inr ⟨j, hi⟩ : CutVar i) ≠ .inr k :=
      fun e => h (congrArg row e)
    simp only [Function.update_of_ne he]

private theorem chart_update (p : Bool) (z : CutVar i → ℂ) (k : CutVar i) (t : ℂ) :
    S.chart p (Function.update z k t) =
      Function.update (S.chart p z) (row k) (S.chart p (Function.update z k t) (row k)) := by
  funext j
  by_cases h : j = row k
  · subst j; simp
  have hu : (Sum.inl j : CutVar i) ≠ k := fun e => h (congrArg row e)
  have hv : S.V (Function.update z k t) j = S.V z j := by
    cases k with
    | inl k => exact S.V_update_left _ _ _ _
    | inr k => exact S.V_update_of_ne _ _ _ _ h
  rw [Function.update_of_ne h]
  simp only [chart, turn, hv, S.U_update_of_ne _ _ _ _ hu]

private theorem turn_partial (p : Bool) (z : CutVar i → ℂ) (j : ι) :
    HasDerivAt (fun t => S.turn p (Function.update z (.inl j) t) j)
      (S.turn p z j * (signI p * β B)) (z (.inl j)) := by
  simp only [turn, U, Function.update_self]
  exact (((hasDerivAt_const_mul (β B : ℂ)).const_add
    (center A S.y j : ℂ)).const_mul (signI p)).cexp

theorem turn_D (p : Bool) (z : CutVar i → ℂ) (k : CutVar i) (j : ι) :
    S.source.D k (fun x => S.turn p x j) z =
      (if .inl j = k then signI p * β B else 0) * S.turn p z j := by
  by_cases he : .inl j = k
  · subst k
    simp only [Product.D, source_left, ↓reduceIte, one_mul]
    rw [(S.turn_partial p z j).deriv, mul_comm]
  · simp only [Product.D, turn, S.U_update_of_ne _ _ _ _ he, deriv_const, mul_zero,
      ite_eq_right he, zero_mul]

private def slope (p : Bool) (z : CutVar i → ℂ) : CutVar i → ℂ
  | .inl j => if j ∈ A.euler then S.chart p z j * (signI p * β B) else (β B : ℂ)
  | .inr j => if j.val ∈ A.euler then phaseRadius B * S.turn p z j.val else signI p * β B

private theorem chart_partial (p : Bool) (z : CutVar i → ℂ) (k : CutVar i) :
    HasDerivAt (fun t => S.chart p (Function.update z k t) (row k))
      (S.slope p z k) (z k) := by
  cases k with
  | inl j =>
    by_cases hj : j ∈ A.euler
    · simp only [row, Sum.elim_inl, id_eq, slope, chart, ite_eq_left hj, V_update_left, mul_assoc]
      exact (S.turn_partial p z j).const_mul _
    · simp only [row, Sum.elim_inl, id_eq, slope, chart, ite_eq_right hj,
        V_update_left, U, Function.update_self]
      exact ((hasDerivAt_const_mul (β B : ℂ)).const_add _).add_const _
  | inr j =>
    have hu : (Sum.inl j.val : CutVar i) ≠ .inr j := by simp
    simp only [row, Sum.elim_inr, slope, chart, turn, S.U_update_of_ne _ _ _ _ hu,
      V, dite_eq_right j.property, Function.update_self]
    by_cases hj : j.val ∈ A.euler
    · simp only [ite_eq_left hj]
      exact (hasDerivAt_const_mul (phaseRadius B : ℂ)).mul_const _
    · simp only [ite_eq_right hj]
      exact (((hasDerivAt_const_mul (β B : ℂ)).const_add _).const_mul _).const_add _

variable [Fintype ι]

theorem turn_diff (p : Bool) (z : CutVar i → ℂ) (j : ι) :
    DifferentiableAt ℂ (fun x => S.turn p x j) z := by
  unfold turn U
  fun_prop

theorem chart_diff (p : Bool) (z : CutVar i → ℂ) :
    DifferentiableAt ℂ (S.chart p) z := by
  apply differentiableAt_pi.mpr
  intro j
  have hv : DifferentiableAt ℂ (fun x => S.V x j) z := by
    unfold V
    split
    · exact differentiableAt_const _
    · split <;> fun_prop
  unfold chart
  split
  · exact hv.fun_mul (S.turn_diff p z j)
  · unfold U
    fun_prop

/-- Transfer one normalized operator to the corresponding operator on the target. -/
theorem chart_D (p : Bool) (z : CutVar i → ℂ) (k : CutVar i) (F : (ι → ℂ) → ℂ)
    (hf : DifferentiableAt ℂ F (S.chart p z)) :
    S.source.D k (fun x => F (S.chart p x)) z =
      factor A B p k * A.D (row k) F (S.chart p z) := by
  have hd := (coordinate_diff hf (row k)).hasDerivAt
  have ht := S.chart_partial p z k
  let f := fun t => S.chart p (Function.update z k t) (row k)
  have eq₁ : f (z k) = S.chart p z (row k) := by simp [f]
  rw [← eq₁] at hd
  have hder := (hd.comp (z k) ht).deriv
  simp only [Function.comp_def, eq₁, f, ← chart_update] at hder
  unfold Product.D
  rw [hder]
  cases k with
  | inl j =>
    simp only [slope, row, Sum.elim_inl, id_eq, factor, source_left, ↓reduceIte]
    by_cases hj : j ∈ A.euler <;> simp only [hj, ↓reduceIte] <;> ring
  | inr j =>
    simp only [slope, row, Sum.elim_inr, factor, source_right]
    by_cases hj : j.val ∈ A.euler
    · simp only [ite_eq_left hj, chart, V, dite_eq_right j.property]
      ring
    · simp only [hj, ↓reduceIte]
      ring

end

end SharpLN.Annular.Phase
