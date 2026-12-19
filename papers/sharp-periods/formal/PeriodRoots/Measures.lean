module

public import PeriodRoots.Configuration
public import PeriodDlog.Connection

@[expose] public section

/-!
# Linear measurements and their velocities
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set Matrix

variable {r : ℕ} (z : Space (r+1))

theorem vref : (forms r).vector z (ref r) = 1 := by
  simp only [Dlog.Forms.vector,forms,ref_apply,Fin.snoc_last]

theorem vhead : (forms r).vector z (head r) = z (Fin.last r) := by
  simp only [Dlog.Forms.vector,forms,head_apply,Fin.snoc_castSucc]

def slot (i j : Fin r) := if i = j then z i.castSucc else z i.castSucc - z j.castSucc

theorem vpair (i j : Fin r) : (forms r).vector z (pair i j) = slot z i j := by
  simp only [Dlog.Forms.vector,forms,pair_apply,slot,Fin.snoc_castSucc]

theorem speed (a : Fin (tests r)) :
    (forms r).speed z a = (table r *ᵥ Fin.snoc z 0) a := by
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last,Fin.snoc_castSucc,mul_zero,add_zero]
  rfl

theorem sref : (forms r).speed z (ref r) = 0 := by rw [speed,ref_apply,Fin.snoc_last]

theorem shead : (forms r).speed z (head r) = z (Fin.last r) := by rw [speed,head_apply,Fin.snoc_castSucc]

theorem spair (i j : Fin r) : (forms r).speed z (pair i j) = slot z i j := by
  simp only [speed,pair_apply,slot,Fin.snoc_castSucc]

theorem base_iff : z ∈ (forms r).base ↔ (∀ i, z i ≠ 0) ∧ Function.Injective (Fin.init z) := by
  constructor
  · intro h
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [← vhead z]; exact h _
      · simpa only [vpair, slot, ite_true] using (h (pair k k))
    · intro i j he
      by_contra hh
      have hp := h (pair i j)
      rw [vpair,slot,ite_eq_right hh] at hp
      exact hp (sub_eq_zero.mpr he)
  · rintro ⟨hn,hi⟩ a
    refine test_cases (P := fun a => (forms r).vector z a ≠ 0) ?_ ?_ (fun i j => ?_) a
    · rw [vref]; exact one_ne_zero
    · rw [vhead]; exact hn _
    · rw [vpair,slot]
      split
      · exact hn _
      · rename_i h; exact sub_ne_zero.mpr (hi.ne h)

def residues (r : ℕ) : Fin (tests r) → Mat r :=
  Fin.snoc (Fin.snoc (fun t : Fin (r*r) =>
    (1/4 : ℂ) • edge (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    ((-1/2 : ℂ) • 1)) 0

theorem rref : residues r (ref r) = 0 := by simp [residues,ref]

theorem rhead : residues r (head r) = (-1/2 : ℂ) • 1 := by simp [residues,head]

theorem rpair (i j : Fin r) : residues r (pair i j) = (1/4 : ℂ) • edge i j := by
  simp only [residues,pair,Fin.snoc_castSucc,Equiv.symm_apply_apply]

theorem hermitian (a : Fin (tests r)) : (residues r a).IsHermitian := by
  refine test_cases (P := fun a => (residues r a).IsHermitian) ?_ ?_ (fun i j => ?_) a
  · rw [rref]; exact Matrix.isHermitian_zero
  · rw [rhead]; simp [Matrix.IsHermitian]
  · rw [rpair]
    have h : (edge i j)ᴴ = edge i j := edge_hermitian i j
    simp [Matrix.IsHermitian,h]

end SharpPeriods.Roots
