module

public import PeriodGeometry.Model

@[expose] public section

/-!
# Monomial coordinates for ordered measurements

The suffix products encode a list of measurements of increasing
absolute value. Ratios give a preimage in the closed unit box.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset MvPolynomial

variable {p : ℕ}

def suffix (p k : ℕ) : CPoly p := ∏ i : Fin p, if k ≤ i.val then X i else 1

def middle (p k t : ℕ) : CPoly p := ∏ i : Fin p, if k ≤ i.val ∧ i.val < t then X i else 1

theorem cuts {k t : ℕ} (h : k ≤ t) : suffix p k = suffix p t * middle p k t := by
  unfold suffix middle
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : t ≤ i.val
  · simp [hi,h.trans hi,Nat.not_lt.mpr hi]
  · simp [hi,lt_of_not_ge hi]

theorem suffix_succ (i : Fin p) : suffix p i = X i * suffix p (i.val+1) := by
  rw [cuts (Nat.le_succ _), middle, mul_comm]
  have h (j : Fin p) : (i.val ≤ j.val ∧ j.val < i.val+1) ↔ j = i := by
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; subst j; omega
  simp only [h, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

theorem suffix_end : suffix p p = 1 := by
  refine Finset.prod_eq_one fun i _ => ite_eq_right ?_
  exact not_le_of_gt i.isLt

theorem suffix_ne (v : Space p) (h : ∀ i, v i ≠ 0) (k : ℕ) : eval v (suffix p k) ≠ 0 := by
  rw [suffix,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by split <;> simp_all

def tails (v : Space p) : Space p := fun i => eval v (suffix p i)

def next (a : Space p) (k : ℕ) := if h : k < p then a ⟨k,h⟩ else 1

def ratios (a : Space p) : Space p := fun i => a i / next a (i.val+1)

theorem next_ne (a : Space p) (ha : ∀ i, a i ≠ 0) (k : ℕ) : next a k ≠ 0 := by
  unfold next
  split <;> simp_all

theorem ratios_ne (a : Space p) (ha : ∀ i, a i ≠ 0) (i : Fin p) : ratios a i ≠ 0 :=
  div_ne_zero (ha i) (next_ne a ha _)

theorem ratios_le (a : Space p) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ i, ‖a i‖ ≤ 1) (hs : Monotone (fun i => ‖a i‖)) (i : Fin p) :
    ‖ratios a i‖ ≤ 1 := by
  rw [ratios,norm_div,div_le_one₀ (norm_pos_iff.mpr (next_ne a ha _)),next]
  split
  · exact hs (Nat.le_succ _)
  · rw [norm_one]; exact hb i

theorem tails_ratios (a : Space p) (ha : ∀ i, a i ≠ 0) : tails (ratios a) = a := by
  have h (k : ℕ) (hk : k ≤ p) : eval (ratios a) (suffix p k) = next a k := by
    induction hk using Nat.decreasingInduction with
    | self => simp [next,suffix_end]
    | of_succ k hk ih =>
      rw [suffix_succ (⟨k,hk⟩ : Fin p),map_mul,eval_X,ih,ratios,div_mul_cancel₀ _ (next_ne a ha _)]
      simp [next,hk]
  funext i
  rw [tails, h _ i.isLt.le]
  simp [next]

end SharpPeriods.Dlog
