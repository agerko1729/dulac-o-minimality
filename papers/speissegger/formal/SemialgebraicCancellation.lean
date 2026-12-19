module

public import SemialgebraicBasic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Elimination at a root

On the stratum where `q` specializes to a polynomial of degree `d`, one
step of pseudo-division lowers the degree of `p`. Multiplying by the square
of the leading coefficient preserves signs. Truncation gives the required
global degree bound even at parameters outside the stratum.
-/

@[expose] public section
noncomputable section

namespace Speissegger.Orders.Elimination
open SignType Polynomial
set_option autoImplicit false

abbrev Family (E : Type) [AddCommGroup E] [Module ℝ E] := Polynomial (coeffRing E)

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def spec (p : Family E) (x : E) : Polynomial ℝ := p.map (atPoint x)

lemma spec_degree (p : Family E) (x : E) : (spec p x).natDegree ≤ p.natDegree :=
  natDegree_map_le

lemma spec_deriv (p : Family E) (x : E) : spec p.derivative x = (spec p x).derivative :=
  (derivative_map p _).symm

lemma poly_coeff (p : Family E) (i : ℕ) : Poly (fun x => (spec p x).coeff i) := by
  simp only [spec,coeff_map]
  exact (p.coeff i).property

lemma poly_eval (p : Family E) (t : ℝ) : Poly (fun x => (spec p x).eval t) := by
  let c : coeffRing E := ⟨fun _ => t, .const t⟩
  have e (x : E) : (spec p x).eval t = atPoint x (p.eval c) := by
    change (p.map (atPoint x)).eval (atPoint x c) = _
    rw [eval_map,eval₂_at_apply]
  simp only [e]
  exact (p.eval c).property

lemma degree_le (p : Family E) (d : ℕ) :
    Semialgebraic (fun x => (spec p x).natDegree ≤ d) := by
  have H (i : Fin (p.natDegree+1)) : Semialgebraic
      (fun x => i.val ≤ d ∨ (spec p x).coeff i.val = 0) :=
    (Semialgebraic.fixed _).either (.zero (poly_coeff p i))
  apply (Semialgebraic.forall_finite H).congr
  intro x
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h n hn
    by_cases hn' : n < p.natDegree+1
    · exact (h ⟨n,hn'⟩).resolve_left hn.not_ge
    exact coeff_eq_zero_of_natDegree_lt ((spec_degree p x).trans_lt (by omega))
  · intro h i
    exact (le_or_gt i.val d).imp_right (h _)

def exactDegree (p : Polynomial ℝ) (d : ℕ) := p.natDegree ≤ d ∧ p.coeff d ≠ 0

lemma degree_test (p : Family E) (d : ℕ) :
    Semialgebraic (fun x => exactDegree (spec p x) d) :=
  (degree_le p d).both (Semialgebraic.zero (poly_coeff p d)).neg

variable {R : Type} [CommRing R]

def truncate (n : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (n+1), monomial i (p.coeff i)

lemma truncate_degree (n : ℕ) (p : Polynomial R) : (truncate n p).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

def cancel (n d : ℕ) (p q : Polynomial R) : Polynomial R :=
  C (q.coeff d ^ 2) * p - C (q.coeff d * p.coeff (n+1)) * (X ^ (n+1-d) * q)

private lemma cancel_degree {p q : Polynomial ℝ} {n d : ℕ} (hp : p.natDegree ≤ n+1)
    (hq : q.natDegree ≤ d) (hd : d ≤ n+1) : (cancel n d p q).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [cancel,coeff_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (show n+1-d ≤ i by omega)]
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with rfl | h
  · rw [show n+1-(n+1-d) = d by omega]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (show q.natDegree < i-(n+1-d) by omega)]
  simp

def lower (n d : ℕ) (p q : Family E) := truncate n (cancel n d p q)

lemma lower_sign {p q : Family E} {n d : ℕ} (hp : p.natDegree ≤ n+1) (hd : d ≤ n+1)
    {x : E} (he : exactDegree (spec q x) d) {t : ℝ} (ht : (spec q x).eval t = 0) :
    sign ((spec (lower n d p q) x).eval t) = sign ((spec p x).eval t) := by
  have e : spec (lower n d p q) x = truncate n (cancel n d (spec p x) (spec q x)) := by
    simp only [lower,truncate,spec,Polynomial.map_sum,map_monomial,← coeff_map]
    simp only [cancel,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
      Polynomial.map_X,coeff_map,map_mul,map_pow]
  have h := cancel_degree ((spec_degree p x).trans hp) he.1 hd
  rw [e,truncate,← as_sum_range' _ _ (Nat.lt_succ_of_le h)]
  simp only [cancel,eval_sub,eval_mul,eval_C,ht,mul_zero,sub_zero,sign_mul,
    sign_pos (sq_pos_of_ne_zero he.2),one_mul]

end Speissegger.Orders.Elimination
