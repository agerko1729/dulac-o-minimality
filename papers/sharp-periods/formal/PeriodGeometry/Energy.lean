module

public import PeriodGeometry.Rectified
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Growth along a radial logarithmic coordinate

In the squared Frobenius norm the scalar shift dominates both
the left and the right action. The energy therefore increases
as the radius increases, even if the rectangular system is
not flat on its full target space.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix SharpPeriods.Exponential

namespace SharpPeriods.Boxes.Energy

variable {l r : ℕ}

def square (Y : Rect l r) := ∑ i, ∑ j, ‖Y i j‖^2

def pair (X Y : Rect l r) := ∑ i, ∑ j, inner ℝ (X i j) (Y i j)

theorem square_nonneg (X : Rect l r) : 0 ≤ square X := by unfold square; positivity

theorem square_bound (X : Rect l r) (i : Fin l) (j : Fin r) : ‖X i j‖^2 ≤ square X := by
  have h : ‖X i j‖^2 ≤ ∑ b : Fin r, ‖X i b‖^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg ‖X i b‖) (Finset.mem_univ j)
  refine h.trans (Finset.single_le_sum (f := fun a => ∑ b, ‖X a b‖^2) ?_ (Finset.mem_univ i))
  intro a _
  positivity

theorem pair_add (X Y Z : Rect l r) : pair X (Y+Z) = pair X Y + pair X Z := by
  simp only [pair, Matrix.add_apply, inner_add_right, Finset.sum_add_distrib]

theorem pair_sub (X Y Z : Rect l r) : pair X (Y-Z) = pair X Y - pair X Z := by
  simp only [pair, Matrix.sub_apply, inner_sub_right, Finset.sum_sub_distrib]

theorem pair_shift (X : Rect l r) (N : ℕ) : pair X ((N : ℂ) • X) = N * square X := by
  unfold pair square
  have he (x : ℂ) : (N : ℂ) • x = (N : ℝ) • x := by simp
  simp only [Matrix.smul_apply, he, real_inner_smul_right, real_inner_self_eq_norm_sq, Finset.mul_sum]

private theorem inner_bound (x y c : ℂ) {B : ℝ} (h : ‖c‖ ≤ B) :
    |inner ℝ x (c*y)| ≤ B/2 * (‖x‖^2+‖y‖^2) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_mul]
  have hb := (norm_nonneg _).trans h
  have hs : ‖x‖ * ‖y‖ ≤ (‖x‖^2+‖y‖^2)/2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  calc
    _ = ‖c‖ * (‖x‖ * ‖y‖) := by ring
    _ ≤ B * ((‖x‖^2+‖y‖^2)/2) := mul_le_mul h hs (by positivity) hb
    _ = _ := by ring

private theorem vector_bound (X : Mat r) (v : Fin r → ℂ) {B : ℝ} (hB : ∀ i j, ‖X i j‖ ≤ B) :
    |∑ i, inner ℝ (v i) ((X *ᵥ v) i)| ≤ r * B * ∑ i, ‖v i‖^2 := by
  simp only [mulVec, dotProduct, inner_sum]
  calc
    _ ≤ ∑ i, ∑ j, |inner ℝ (v i) (X i j * v j)| :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ i, ∑ j, B/2 * (‖v i‖^2+‖v j‖^2) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => inner_bound _ _ _ (hB i j)
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem left_bound (A : Mat l) (X : Rect l r) {B : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ B) :
    |pair X (A*X)| ≤ l * B * square X := by
  have h (j : Fin r) : |∑ i, inner ℝ (X i j) ((A*X) i j)| ≤ l*B*∑ i, ‖X i j‖^2 :=
    vector_bound A (fun i => X i j) ha
  unfold pair square
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => ‖X i j‖^2), Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => h j)

theorem right_bound (A : Mat r) (X : Rect l r) {B : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ B) :
    |pair X (X*A)| ≤ r * B * square X := by
  have hp (Y : Rect l r) : pair X.transpose Y.transpose = pair X Y := Finset.sum_comm
  have hs : square X.transpose = square X := Finset.sum_comm
  rw [← hp, ← hs, transpose_mul]
  exact left_bound A.transpose X.transpose (fun i j => ha j i)

theorem shifted_nonneg (X : Rect l r) (L : Mat l) (M : Mat r) {B T N : ℕ}
    (hL : ∀ i j, ‖L i j‖ ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ T) (hn : l*B+r*T ≤ N) :
    0 ≤ pair X (L*X + ((N : ℂ) • X - X*M)) := by
  rw [pair_add, pair_sub, pair_shift]
  have h₁ := neg_le_of_abs_le (left_bound L X hL)
  have h₂ := le_of_abs_le (right_bound M X hM)
  have h₃ := mul_le_mul_of_nonneg_right (show (l : ℝ)*B+r*T ≤ N by exact_mod_cast hn) (square_nonneg X)
  linarith

theorem deriv {X : ℝ → Rect l r} {Y : Rect l r} {z : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => X t i j) (Y i j) z) :
    HasDerivAt (fun t => square (X t)) (2 * pair (X z) Y) z := by
  simp only [square, pair, Finset.mul_sum]
  exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).norm_sq)

end SharpPeriods.Boxes.Energy
