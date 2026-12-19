module

public import PeriodDlog.Order

@[expose] public section

/-!
# Triangular projection in a fixed ordering
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set

namespace Choice

variable {p n : ℕ} {M : Matrix (Fin p) (Fin n) ℂ} (C : Choice M)

def projection : ℕ → Matrix (Fin n) (Fin p) ℂ
  | 0 => 0
  | k+1 => if hk : k < p then C.correct (projection k) ⟨k,hk⟩ else projection k

theorem matches_input (k : ℕ) (hk : k ≤ p) (y : Space n) (i : Fin p) (hi : i.val < k) :
    (M *ᵥ (C.projection k *ᵥ (M *ᵥ y))) i = (M *ᵥ y) i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have h : k < p := by omega
    let j : Fin p := ⟨k,h⟩
    rw [projection, dite_eq_left h]
    by_cases he : i = j
    · subst i; exact C.restores _ _ _ (fun t ht => ih (by omega) t ht)
    have ht : i.val < k := by
      have hn : i.val ≠ k := fun he' => he (Fin.ext he')
      omega
    rw [C.earlier _ (show i < j from ht)]
    exact ih (by omega) i ht

theorem annihilates (x : Space p) (k : ℕ) (hk : k ≤ p) (h : ∀ i : Fin p, i.val < k → x i = 0) :
    C.projection k *ᵥ x = 0 := by
  induction k with
  | zero => simp [projection]
  | succ k ih =>
    have ht : k < p := by omega
    rw [projection, dite_eq_left ht, C.correct_apply, ih (by omega) (fun i hi => h _ (by omega)),
      h ⟨k,ht⟩ (by simp)]
    simp

theorem unchanged (k : ℕ) (hk : k ≤ p) (x : Space p) (i : Fin p) (hi : i.val < k) :
    (M *ᵥ (C.projection k *ᵥ x)) i = (M *ᵥ (C.projection (i.val+1) *ᵥ x)) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i.val = k
    · rw [he]
    have ht : k < p := by omega
    rw [projection, dite_eq_left ht, C.earlier _ (show i < ⟨k,ht⟩ from (show i.val < k by omega))]
    exact ih (by omega) (by omega)

def matrix := C.projection p

theorem triangular {i j : Fin p} (h : i < j) : (M * C.matrix) i j = 0 := by
  let x : Space p := Pi.single j 1
  have hh : ∀ t : Fin p, t.val < i.val+1 → x t = 0 := by
    intro t ht
    have he : t ≠ j := by intro h'; subst t; omega
    simp [x,he]
  have he := C.unchanged p le_rfl x i i.isLt
  rw [C.annihilates x _ i.isLt hh, Matrix.mulVec_zero, Pi.zero_apply, mulVec_mulVec] at he
  simpa [x,matrix] using he

theorem inverse (h : Function.Injective M.mulVec) (z : Space n) :
    C.matrix *ᵥ (M *ᵥ z) = z := h (funext fun i => C.matches_input p le_rfl z i i.isLt)

end Choice

end SharpPeriods.Dlog
