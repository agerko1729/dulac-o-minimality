module

public import SharpLN.SmoothRows
public import SharpLN.SmoothAngles
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Overlapping open regions for the angle estimates

The chosen determinant may be as small as half the largest
absolute minor. The strict inequality leaves an open region
of the original smooth piece and suffices for the angle bound.
-/

namespace SharpLN.SmoothSA

open FiberDescent Set Minors Function Ordinary MvPolynomial

noncomputable section

set_option autoImplicit false

variable {m q r k B D : ℕ}
  (e : Keys r k ≃ Fin m) (p : Fin r → Pol m) (P : Bundle m q) (s : Fin k → Fin q)

def region := {x | ∀ t, |(square e p P t x).det| < 2 * |(square e p P s x).det|}

def checkMinor (t : Fin k → Fin q) := C 4 * minor e p P s ^ 2 - minor e p P t ^ 2

theorem check_eval (x : E m) : x ∈ region e p P s ↔
    ∀ t, 0 < MvPolynomial.eval (coords x) (checkMinor e p P s t) := by
  apply forall_congr'
  intro t
  rw [checkMinor,eval_sub,eval_mul,eval_C,eval_pow,eval_pow,minor_eval,minor_eval,
    sub_pos, ← sq_lt_sq₀ (abs_nonneg _) (by positivity),mul_pow,sq_abs,sq_abs]
  norm_num

theorem region_open : IsOpen (region e p P s) := by
  have he : region e p P s = ⋂ t, {x | 0 < MvPolynomial.eval (coords x) (checkMinor e p P s t)} := by
    ext x
    simpa using check_eval e p P s x
  rw [he]
  exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const
    ((smooth_polynomial _).continuous.comp (EuclideanSpace.equiv (Fin m) ℝ).continuous)

theorem region_cost (hp : ∀ i, (p i).totalDegree ≤ D) (hP : ∀ i j, (P i j).totalDegree ≤ D) :
    SignBudget coords (region e p P s) (q^k + 2*(m*D)) := by
  have hh (t) : (minor e p P t ^ 2).totalDegree ≤ 2*(m*D) :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (minor_degree _ _ _ _ hp hP))
  have ht (t) : (checkMinor e p P s t).totalDegree ≤ 2*(m*D) :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simpa using hh s)) (hh t))
  have h := budget_tests (c := coords) (X := region e p P s) _ ht fun x y hy =>
    (check_eval e p P s x).trans ((forall_congr' fun t => (hy t).1).trans (check_eval e p P s y).symm)
  simpa using h

theorem region_cover {x : E m} (h : ∃ s, Injective (completeD (k := k) p P s x)) :
    ∃ s, x ∈ region e p P s := by
  obtain ⟨s,hs⟩ := h
  let f (t : Fin k → Fin q) := |(square e p P t x).det|
  have hf : 0 < f s := abs_pos.mpr ((complete_iff _ _ _ _ _).mp hs)
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ f ⟨s,Finset.mem_univ s⟩
  have h₀ := hf.trans_le (ht _ (Finset.mem_univ s))
  exact ⟨t,fun j => (ht j (Finset.mem_univ _)).trans_lt (show f t < 2*f t by linarith)⟩

theorem region_det {x : E m} (hx : x ∈ region e p P s) : (square e p P s x).det ≠ 0 := by
  intro he
  have h := hx s
  simp [he] at h

theorem region_angle (hk : k ≤ q) (hq : q ≤ 2*B) {x : E m} (hx : x ∈ region e p P s)
    (v : E m) (hv : fderiv ℝ (level p) x v = 0) :
    inclination B * ‖evaluate P x v‖ ≤ ‖projection s (evaluate P x v)‖ := by
  refine angle_bound hk hq _ _ fun i => ?_
  rw [← row_apply e P x v i]
  refine row_bound (square e p P s x) _ _ _ (region_det _ _ _ _ hx) ?_ ?_
  · rw [square_apply]
    change Sum.elim (fderiv ℝ (level p) x v) _ = _
    rw [hv]
    rfl
  · intro j
    rw [replace_row]
    exact (hx _).le

end
end SharpLN.SmoothSA
