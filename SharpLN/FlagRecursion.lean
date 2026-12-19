module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Polynomial growth in the dimension descent of Lemma 2.1

A score exponent for semialgebraic operations and zero-dimensional
fibers is supplied as data. The recurrence in `count_le` permits a
different score at each node, provided it is bounded by the same
polynomial. The angle is absent from the degree estimate.
-/

namespace SharpLN.FlagRecursion

set_option autoImplicit false

open scoped BigOperators

/-- The terms account respectively for components, summands, weighted
flags and the increase of degree in the child bound. -/
def step (r e : ℕ) : ℕ := r + r + r*(2*r) + (r+2)*e

/-- Increase the starting exponent at most once per dimension. -/
def exponent (r n : ℕ) : ℕ := Nat.rec r (fun _ e => step r e) n

/-- Dimensions are bounded by the target dimension `q`. -/
def uniformExponent (score : ℕ → ℕ → ℕ) (m q : ℕ) : ℕ :=
  exponent (score m q + q) q

theorem step_primrec : Primrec₂ step :=
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp .fst .fst)
      (Primrec.nat_mul.comp .fst (Primrec.nat_mul.comp (.const _) .fst)))
    (Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const _)) .snd)).to₂

theorem exponent_primrec : Primrec₂ exponent :=
  Primrec.nat_rec .id (step_primrec.comp₂ .left (Primrec.snd.comp₂ .right))

theorem uniformExponent_primrec {score : ℕ → ℕ → ℕ} (hs : Primrec₂ score) :
    Primrec₂ (uniformExponent score) :=
  exponent_primrec.comp₂ (Primrec.nat_add.comp₂ hs .right) .right

theorem le_step (r e : ℕ) : e ≤ step r e := by
  have h := Nat.mul_le_mul_right e (show 1 ≤ r+2 by omega)
  unfold step
  omega

/-- The factor `P` outside the sum allows for starting on each connected
component separately. A flag of length `j+1` incurs `P^(2*(j+1))`
for its choices and its incidence weight. -/
theorem step_bound {r k D P e : ℕ} (hk : k ≤ r) (hP : P ≤ (D+2)^r) :
    P * (∑ j ∈ Finset.range k, P^(2*(j+1)) * (P+2)^e) ≤ (D+2)^step r e := by
  let x := D+2
  have h2 : 2 ≤ x := by omega
  have hx : 0 < x := by omega
  have hp : P ≤ x^r := hP
  have hnum : k ≤ x^r :=
    (hk.trans (Nat.lt_two_pow_self.le)).trans (Nat.pow_le_pow_left h2 _)
  have hbase : P+2 ≤ x^(r+2) := by
    have hone : 1 ≤ x^r := Nat.one_le_pow _ _ hx
    have hfour : 4 ≤ x^2 := Nat.pow_le_pow_left h2 2
    rw [pow_add]
    exact (show P+2 ≤ x^r*4 by omega).trans (Nat.mul_le_mul_left _ hfour)
  have hchild : (P+2)^e ≤ x^((r+2)*e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hbase _
  have hterms : (∑ j ∈ Finset.range k, P^(2*(j+1)) * (P+2)^e) ≤
      k * (x^(r*(2*r)) * x^((r+2)*e)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, x^(r*(2*r)) * x^((r+2)*e) := by
        apply Finset.sum_le_sum
        intro j hj
        refine Nat.mul_le_mul ?_ hchild
        have hj' := Finset.mem_range.mp hj
        rw [pow_mul x]
        exact (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by positivity)
          (show 2 * (j+1) ≤ 2*r by omega))
      _ = _ := by simp
  calc
    _ ≤ x^r * (x^r * (x^(r*(2*r)) * x^((r+2)*e))) :=
      Nat.mul_le_mul hp (hterms.trans (Nat.mul_le_mul_right _ hnum))
    _ = x^step r e := by simp only [step, pow_add, mul_assoc]

/-- The relation records attainable finite sample sizes. The reduction
may use any common upper bound `V` on samples in smaller dimensions
with semialgebraic complexities up to `P`. -/
theorem count_le (R : ℕ → ℕ → ℕ → Prop) (score : ℕ → ℕ → ℕ) (m q : ℕ)
    (base : ∀ D N, R 0 D N → N ≤ (D+2)^(score m q))
    (reduce : ∀ k D N, 0 < k → k ≤ q → R k D N →
      ∃ P ≤ (D+2)^(score m q), ∀ V : ℕ,
        (∀ j < k, ∀ D' ≤ P, ∀ N', R j D' N' → N' ≤ V) →
        N ≤ P * (∑ j ∈ Finset.range k, P^(2*(j+1)) * V))
    {k D N : ℕ} (hk : k ≤ q) (hN : R k D N) :
    N ≤ (D+2)^(uniformExponent score m q) := by
  let r := score m q + q
  have hsc (D : ℕ) : (D+2)^(score m q) ≤ (D+2)^r :=
    Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
  have hind : ∀ n ≤ q, ∀ k ≤ n, ∀ D N, R k D N → N ≤ (D+2)^(exponent r n) := by
    intro n
    induction n with
    | zero =>
      intro hn k hk D N hN
      obtain rfl : k = 0 := by omega
      exact (base D N hN).trans (hsc D)
    | succ n ih =>
      intro hn k hk D N hN
      change N ≤ (D+2)^(step r (exponent r n))
      by_cases hkn : k ≤ n
      · exact (ih (by omega) k hkn D N hN).trans
          (Nat.pow_le_pow_right (by omega) (le_step _ _))
      obtain ⟨P, hP, hstep⟩ := reduce k D N (by omega) (by omega) hN
      refine (hstep ((P+2)^(exponent r n)) ?_).trans (step_bound (by omega) (hP.trans (hsc D)))
      intro j hj D' hD' N' hN'
      exact (ih (by omega) j (by omega) D' N' hN').trans (Nat.pow_le_pow_left (by omega) _)
  exact hind q le_rfl k hk D N hN

end SharpLN.FlagRecursion
