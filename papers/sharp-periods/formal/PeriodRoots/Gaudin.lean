module

public import PeriodRoots.Projectors

@[expose] public section

/-!
# Commutation of the Gaudin matrices

Outside the two distinguished rows the equation is a
three-root partial fraction identity. Skew symmetry and
vanishing on the constants determine the remaining block.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Matrix

variable {r : ℕ} {x : Space r} {i j : Fin r}

theorem outside (hx : Function.Injective x) (h : i ≠ j)
    {k : Fin r} (hi : i ≠ k) (hj : j ≠ k) (v : Space r) :
    ((gaudin x i * gaudin x j) *ᵥ v) k = ((gaudin x j * gaudin x i) *ᵥ v) k := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, off x hi, off x hj, off x h.symm,
    off x hj, off x hi, off x h]
  have h₁ := sub_ne_zero.mpr (hx.ne hi)
  have h₂ := sub_ne_zero.mpr (hx.ne hj)
  have h₃ := sub_ne_zero.mpr (hx.ne h)
  have h₄ := sub_ne_zero.mpr (hx.ne h.symm)
  field_simp
  ring

theorem supported_pair {B : Mat r} (hs : B.transpose = -B) (hb : B *ᵥ (1 : Space r) = 0)
    (he : ∀ k, i ≠ k → j ≠ k → ∀ t, B k t = 0) : B = 0 := by
  have hn (k t) : B k t = - B t k := congrArg (fun M : Mat r => M t k) hs
  have hd (k) : B k k = 0 := by
    have hh := hn k k
    linear_combination (1/2 : ℂ) * hh
  have hc (k t) (hi : i ≠ t) (hj : j ≠ t) : B k t = 0 := by rw [hn, he _ hi hj, neg_zero]
  have hij : B i j = 0 := by
    have h := congrFun hb i
    simp only [mulVec,dotProduct,Pi.one_apply,mul_one,Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · exact h
    · intro b _ hbj
      by_cases hbi : i = b
      · subst b; exact hd i
      · exact hc _ _ hbi hbj.symm
    · simp
  ext k t
  by_cases hi : i = k
  · subst k
    by_cases hj : j = t
    · subst t; exact hij
    by_cases ht : i = t
    · subst t; exact hd i
    exact hc _ _ ht hj
  by_cases hj : j = k
  · subst k
    by_cases ht : i = t
    · subst t; simp only [hn j i,hij,neg_zero,Matrix.zero_apply]
    by_cases ht' : j = t
    · subst t; exact hd j
    exact hc _ _ ht ht'
  exact he _ hi hj _

theorem commute (hx : Function.Injective x) (i j : Fin r) :
    Commute (gaudin x i) (gaudin x j) := by
  by_cases h : i = j
  · subst j; exact Commute.refl _
  apply sub_eq_zero.mp
  apply supported_pair (i := i) (j := j)
  · simp only [transpose_sub,transpose_mul,symmetric,neg_sub]
  · rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,constant,constant,mulVec_zero,mulVec_zero,sub_self]
  · intro k hi hj t
    have he := outside hx h hi hj (Pi.single t 1)
    simpa using sub_eq_zero.mpr he

end SharpPeriods.Roots
