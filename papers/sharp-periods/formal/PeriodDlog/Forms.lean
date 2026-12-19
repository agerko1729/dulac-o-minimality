module

public import PeriodDlog.Projection
public import PeriodDlog.Products

@[expose] public section

/-!
# Affine arrangements in homogeneous coordinates

One measurement is the constant one. The linear measurements
in homogeneous coordinates distinguish all points. Additional
coordinate tests may be included among the measurements.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset MvPolynomial Matrix Set

variable {n p : ℕ}

structure Forms (n p : ℕ) where
  linear : Matrix (Fin p) (Fin (n+1)) ℂ
  reference : Fin p
  anchor : ∀ z, (linear *ᵥ z) reference = z (Fin.last n)
  faithful : Function.Injective linear.mulVec

namespace Forms

variable (A : Forms n p)

def vector (z : Space n) := A.linear *ᵥ Fin.snoc z 1

def base : Set (Space n) := {z | ∀ i, A.vector z i ≠ 0}

def sorted (σ : Equiv.Perm (Fin p)) := A.linear.submatrix σ id

theorem sorted_mul (σ : Equiv.Perm (Fin p)) (v : Space (n+1)) :
    A.sorted σ *ᵥ v = (A.linear *ᵥ v) ∘ σ := rfl

theorem sorted_faithful (σ : Equiv.Perm (Fin p)) : Function.Injective (A.sorted σ).mulVec := by
  intro x y h
  rw [sorted_mul, sorted_mul] at h
  apply A.faithful
  funext i
  simpa using congrFun h (σ.symm i)

abbrev Select := ∀ σ, Choice (A.sorted σ)

theorem select_exists : Nonempty A.Select := ⟨fun σ => Classical.choice (choose (A.sorted σ))⟩

structure Frame where
  order : Equiv.Perm (Fin p)
  pick : Choice (A.sorted order)

namespace Frame

variable {A} (F : A.Frame)

def rank (i : Fin p) : ℕ := (F.order.symm i).val

def coordinate (k : Fin (n+1)) : CPoly p :=
  ∑ i, C (F.pick.matrix k i) * suffix p i

def full (v : Space p) := F.pick.matrix *ᵥ tails v

theorem coordinate_eval (v : Space p) (k : Fin (n+1)) :
    eval v (F.coordinate k) = F.full v k := by
  simp only [coordinate,map_sum,map_mul,eval_C,full,tails,mulVec,dotProduct]

def unit (i : Fin p) : CPoly p :=
  ∑ j : Fin p, C ((A.linear * F.pick.matrix) i j) * middle p j (F.rank i)

theorem upper {i j : Fin p} (h : F.rank i < j.val) :
    (A.linear * F.pick.matrix) i j = 0 := by
  have he := F.pick.triangular (show F.order.symm i < j from h)
  simpa only [Matrix.mul_apply, sorted, Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply] using he

theorem factor (v : Space p) (i : Fin p) :
    (A.linear *ᵥ F.full v) i = eval v (suffix p (F.rank i)) * eval v (F.unit i) := by
  rw [full, mulVec_mulVec, unit, map_sum, Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, eval_C, tails]
  by_cases h : j.val ≤ F.rank i
  · rw [cuts h, map_mul]
    ring
  · rw [F.upper (lt_of_not_ge h),zero_mul,zero_mul,mul_zero]

def lead (v : Space p) := F.full v (Fin.last n)

theorem lead_factor (v : Space p) :
    F.lead v = eval v (suffix p (F.rank A.reference)) * eval v (F.unit A.reference) := by
  rw [lead, ← A.anchor (F.full v), F.factor]

end Frame
end Forms

end SharpPeriods.Dlog
