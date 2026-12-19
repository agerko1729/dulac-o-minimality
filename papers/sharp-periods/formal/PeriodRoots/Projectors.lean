module

public import PeriodGeometry.MatrixExp
public import SharpLN.LogNoetherian
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# Symmetric edge matrices for pairs of moving roots

These matrices act by a difference of coordinates supported
at the two ends of an edge. They are unchanged by reversing
the orientation and annihilate constant vectors.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Matrix

variable {r : ℕ}

def mark (i j : Fin r) : ℂ := if i = j then 1 else 0

def diff (i j a : Fin r) := mark i a - mark j a

def edge (i j : Fin r) : Mat r := Matrix.of fun a b => diff i j a * diff i j b

theorem star_mark (i j : Fin r) : star (mark i j) = mark i j := by
  unfold mark; split <;> simp

theorem weighted_mark (i : Fin r) (v : Space r) : ∑ j, mark i j * v j = v i := by
  simp [mark]

theorem weighted_diff (i j : Fin r) (v : Space r) : ∑ a, diff i j a * v a = v i - v j := by
  simp only [diff,sub_mul,Finset.sum_sub_distrib,weighted_mark]

theorem edge_action (i j : Fin r) (v : Space r) (a : Fin r) :
    (edge i j *ᵥ v) a = diff i j a * (v i - v j) := by
  simp only [edge,mulVec,dotProduct,Matrix.of_apply,mul_assoc,← Finset.mul_sum,weighted_diff]

theorem edge_swap (i j : Fin r) : edge j i = edge i j := by
  ext a b
  simp only [edge,diff,Matrix.of_apply]
  ring

theorem edge_self (i : Fin r) : edge i i = 0 := by ext; simp [edge,diff]

theorem edge_symm (i j : Fin r) : (edge i j).transpose = edge i j := by
  ext a b
  exact mul_comm ..

theorem edge_hermitian (i j : Fin r) : (edge i j).IsHermitian := by
  change _ᴴ = _
  ext a b
  simp only [conjTranspose_apply,edge,Matrix.of_apply,diff,star_mul,star_sub,star_mark]

def gaudin (x : Space r) (i : Fin r) : Mat r := ∑ j, (x i - x j)⁻¹ • edge i j

theorem symmetric (x : Space r) (i : Fin r) : (gaudin x i).transpose = gaudin x i := by
  simp only [gaudin,Matrix.transpose_sum,Matrix.transpose_smul,edge_symm]

theorem act (x : Space r) (i : Fin r) (v : Space r) (a : Fin r) :
    (gaudin x i *ᵥ v) a = ∑ j, (x i - x j)⁻¹ * (diff i j a * (v i - v j)) := by
  simp only [gaudin,Matrix.sum_mulVec,Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,smul_eq_mul,edge_action]

theorem constant (x : Space r) (i : Fin r) : gaudin x i *ᵥ (1 : Space r) = 0 := by
  ext a; simp [act]

theorem off (x : Space r) {i k : Fin r} (hi : i ≠ k) (v : Space r) :
    (gaudin x i *ᵥ v) k = (v k - v i) / (x i - x k) := by
  rw [act, Finset.sum_eq_single k]
  · simp [diff,mark,hi,div_eq_inv_mul]
  · intro j _ h; simp [diff,mark,hi,h]
  · simp

end SharpPeriods.Roots
