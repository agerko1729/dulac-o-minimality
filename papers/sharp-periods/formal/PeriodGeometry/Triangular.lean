module

public import PeriodGeometry.BasisChange
public import PeriodGeometry.EigenBasis

@[expose] public section

/-!
# Simultaneous triangularization in finite dimension

Split off a common eigenvector. The lower-right blocks of this
family still commute. The change of basis on the quotient lifts
by fixing the first coordinate.
-/

noncomputable section

set_option autoImplicit false

open Matrix

namespace SharpPeriods.Exponential

variable {s r : ℕ}

private def top (A : Mat (r+1)) : Prop := ∀ i : Fin r, A i.succ 0 = 0

private def cut (A : Mat (r+1)) : Mat r := fun i j => A i.succ j.succ

private theorem top_mul {A B : Mat (r+1)} (ha : top A) (hb : top B) : top (A*B) := by
  intro i
  rw [mul_apply, Fin.sum_univ_succ]
  simp [ha i, show ∀ j : Fin r, B j.succ 0 = 0 from hb]

private theorem cut_mul {A : Mat (r+1)} (ha : top A) (B : Mat (r+1)) :
    cut (A*B) = cut A * cut B := by
  ext i j
  change (A*B) i.succ j.succ = (cut A * cut B) i j
  rw [mul_apply, mul_apply, Fin.sum_univ_succ, ha i, zero_mul, zero_add]
  rfl

private def block (B : Mat r) : Mat (r+1) :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (fun j => B i j))

private theorem block_one : block (1 : Mat r) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [block, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero _)]

private theorem block_mul (A B : Mat r) : block (A*B) = block A * block B := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [block, Matrix.mul_apply]

private def lift (U : (Mat r)ˣ) : (Mat (r+1))ˣ where
  val := block U.val
  inv := block U.inv
  val_inv := by rw [← block_mul, U.val_inv, block_one]
  inv_val := by rw [← block_mul, U.inv_val, block_one]

private theorem lift_upper {A : Mat (r+1)} (ha : top A) (U : (Mat r)ˣ)
    (h : (conjugate U (cut A)).IsUpperTriangular) : (conjugate (lift U) A).IsUpperTriangular := by
  let B := conjugate (lift U) A
  have ht (M : Mat r) : top (block M) := fun _ => rfl
  have hl : top ((↑(lift U)⁻¹ : Mat (r+1)) * A) := top_mul (ht _) ha
  have hh : top B := top_mul hl (ht _)
  have he : cut B = conjugate U (cut A) := by
    unfold B conjugate
    rw [cut_mul hl, cut_mul (show top (↑(lift U)⁻¹ : Mat (r+1)) from ht _)]
    rfl
  intro i j hij
  change B i j = 0
  change j < i at hij
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
  by_cases hj : j = 0
  · subst j; exact hh i
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hj
  change cut B i j = 0
  rw [he]
  exact h (show j < i by simpa using hij)

private theorem top_of_eigenvector (M : Mat (r+1)) (U : (Mat (r+1))ˣ)
    {v : Fin (r+1) → ℂ} (he : (U : Mat (r+1)) *ᵥ Pi.single 0 1 = v)
    {a : ℂ} (hv : M *ᵥ v = a • v) : top (conjugate U M) := by
  have h : conjugate U M *ᵥ Pi.single 0 1 = a • (Pi.single 0 1 : Fin (r+1) → ℂ) := by
    rw [conjugate, ← mulVec_mulVec, he, ← mulVec_mulVec, hv, mulVec_smul, ← he,
      mulVec_mulVec, Units.inv_mul, one_mulVec]
  intro i
  simpa [mulVec_single_one] using congrFun h i.succ

/-- The same basis makes every matrix upper triangular. -/
theorem triangularize (M : Fin s → Mat r) (hc : Commuting M) :
    ∃ U : (Mat r)ˣ, ∀ i, (conjugate U (M i)).IsUpperTriangular := by
  induction r with
  | zero => exact ⟨1,fun _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨v,hv,ha⟩ := common_vector M hc
    obtain ⟨U,hU⟩ := change_first v hv
    let B := fun i => conjugate U (M i)
    have hb : Commuting B := conjugate.commute U hc
    have ht i : top (B i) := by
      obtain ⟨a,ha⟩ := ha i
      exact top_of_eigenvector _ _ hU ha
    have he : Commuting (fun i => cut (B i)) := by
      intro i j
      change cut (B i) * cut (B j) = cut (B j) * cut (B i)
      rw [← cut_mul (ht i), ← cut_mul (ht j), (hb i j).eq]
    obtain ⟨V,hV⟩ := ih _ he
    refine ⟨U * lift V,fun i => ?_⟩
    rw [conjugate.compose]
    exact lift_upper (ht i) _ (hV i)

end SharpPeriods.Exponential
