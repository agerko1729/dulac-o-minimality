module

public import PeriodConnection.Coefficients

@[expose] public section

/-!
# Extracting full powers from a monomial

The constant block handles degrees below the upper limit. Above
m times d, a monomial in m variables has at least one factor
which is a full d-th power of a variable.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m : ℕ}

def block (d : ℕ) : Option (Fin m) → Poly m
  | none => 1
  | some j => X j ^ d

theorem block_degree (d : ℕ) (j : Option (Fin m)) : (block d j).totalDegree ≤ d := by
  cases j <;> simp [block]

theorem extract_blocks (d q : ℕ) (e : Fin m →₀ ℕ) (c : ℝ) (h : e.degree ≤ (m+q)*d) :
    ∃ (b : Poly m) (l : List (Option (Fin m))), b.totalDegree ≤ m*d ∧ l.length = q ∧
      monomial e c = b * (l.map (block d)).prod := by
  induction q generalizing e with
  | zero =>
    exact ⟨monomial e c, [], (totalDegree_monomial_le _ _).trans h, rfl, (mul_one _).symm⟩
  | succ q ih =>
    by_cases hc : e.degree ≤ (m+q)*d
    · obtain ⟨b, l, hb, hl, he⟩ := ih _ hc
      exact ⟨b, none::l, hb, by simp [hl], by simpa [block] using he⟩
    have hx : ∃ j, d ≤ e j := by
      by_contra! h'
      apply hc
      rw [Finsupp.degree_eq_sum]
      calc
        _ ≤ ∑ _ : Fin m, d := Finset.sum_le_sum (fun j _ => (h' j).le)
        _ = m*d := by simp
        _ ≤ (m+q)*d := Nat.mul_le_mul_right d (Nat.le_add_right m q)
    obtain ⟨j, hj⟩ := hx
    let a := Finsupp.single j d
    have ha : a ≤ e := Finsupp.single_le_iff.mpr hj
    have he : e - a + a = e := tsub_add_cancel_of_le ha
    have hk : (e-a).degree ≤ (m+q)*d := by
      have hd := congrArg Finsupp.degree he
      simp only [map_add, a, Finsupp.degree_single] at hd
      rw [← Nat.add_assoc, Nat.add_mul, one_mul] at h
      exact Nat.le_of_add_le_add_right (hd.le.trans h)
    obtain ⟨b, l, hb, hl, hm⟩ := ih _ hk
    refine ⟨b, some j::l, hb, by simp [hl], ?_⟩
    have hu : monomial (e-a) c * block d (some j) = monomial e c := by
      rw [block, X_pow_eq_monomial, monomial_mul_monomial, ← show Finsupp.single j d = a from rfl,
        mul_one, he]
    rw [← hu, hm, List.map_cons, List.prod_cons, mul_assoc, mul_comm (block d (some j))]

end SharpPeriods.Connection
