module

public import PeriodTriangulation.Along
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

@[expose] public section

/-!
# A finite grid of admissible directions

One direction from a grid of size `(D+1)^m` works
for every translate of some line through the fiber.
All coordinates of a direction are positive.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

namespace Directions

open MvPolynomial Fintype

variable {m D : ℕ}

def points (D : ℕ) := (Finset.range (D+1)).image (fun i : ℕ => (i : ℝ)+1)

theorem count_points (D : ℕ) : (points D).card = D+1 := by
  have hi : Function.Injective (fun i : ℕ => (i : ℝ)+1) := fun _ _ h => Nat.cast_injective (add_right_cancel h)
  simp [points,Finset.card_image_of_injective _ hi]

def grid (m D : ℕ) : Finset (Fin m → ℝ) := piFinset (fun _ => points D)

theorem card_grid (m D : ℕ) : (grid m D).card = (D+1)^m := by
  simp [grid,count_points]

theorem grid_bounds {v : Fin m → ℝ} (h : v ∈ grid m D) (i : Fin m) : v i ∈ Icc 1 ((D : ℝ)+1) := by
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (mem_piFinset.mp h i)
  have hl : j ≤ D := by have := Finset.mem_range.mp hj; omega
  rw [← he]
  exact ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),add_le_add_left (Nat.cast_le.mpr hl) _⟩

theorem exists_direction {p : MvPolynomial (Fin m) ℝ} (hd : p.totalDegree ≤ D) (hp : p ≠ 0) :
    ∃ v ∈ grid m D, eval v (top p) ≠ 0 := by
  by_contra! h
  have hz : (grid m D).filter (fun v => eval v (top p) = 0) = grid m D := Finset.filter_eq_self.mpr h
  have ht := schwartz_zippel_totalDegree (top_ne p hp) (points D)
  change (((grid m D).filter (fun v => eval v (top p) = 0)).card : ℚ≥0) /
    ((points D).card : ℚ≥0)^m ≤ (top p).totalDegree / ((points D).card : ℚ≥0) at ht
  rw [hz,card_grid,count_points,Nat.cast_pow,div_self (by positivity)] at ht
  have hd' : (top p).totalDegree < D+1 := Nat.lt_succ_of_le ((top_le p).trans hd)
  exact ht.not_gt ((div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hd'))

end Directions


end SharpPeriods.Triangulating
