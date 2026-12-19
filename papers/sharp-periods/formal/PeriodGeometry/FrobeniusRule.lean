module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Module.LinearMap.End

@[expose] public section

/-!
# Prime powers of commuting differential perturbations

For a derivation plus multiplication, the prime power
contains only the prime powers and an iterated commutator.
An auxiliary polynomial records the occurrences of the
multiplication operator. Its derivative is constant in
prime characteristic.
-/

noncomputable section

set_option autoImplicit false

open Finset Function

namespace SharpPeriods.Arithmetic

section

variable {M N : Type*} [AddCommGroup N] (U : N →+ N) (V : M → M) (H : ℕ → M → N)
    (h : ∀ i x, U (H i x) = H i (V x) + H (i+1) x)

include h in
theorem iterate_rule (n : ℕ) (x : M) :
    U^[n] (H 0 x) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • H ij.1 (V^[ij.2] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => H i (V^[j] x)) n]
    simp only [iterate_succ_apply',ih,map_sum,map_nsmul,h,smul_add,sum_add_distrib,add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]

include h in
theorem prime_rule {p : ℕ} (hp : p.Prime) (hn : ∀ z : N, p • z = 0) (x : M) :
    U^[p] (H 0 x) = H 0 (V^[p] x) + H p x := by
  rw [iterate_rule U V H h]
  have ht : {(0,p),(p,0)} ⊆ antidiagonal p := by simp [insert_subset_iff]
  have he : (0,p) ≠ (p,0) := fun h => hp.ne_zero (Prod.mk.inj h).2
  rw [← sum_subset ht]
  · simp [he]
  rintro ⟨i,j⟩ hij hs
  simp only [mem_antidiagonal,mem_insert,mem_singleton,Prod.mk.injEq] at hij hs
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (k := i) (by omega) (by omega)
  rw [ha,mul_smul,hn]

theorem cancel_small {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hl : k < p)
    {x : N} (h₁ : p • x = 0) (h₂ : k • x = 0) : x = 0 := by
  have ha : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₁
  have hb : addOrderOf x ∣ k := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₂
  rcases (Nat.dvd_prime hp).mp ha with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h
  rw [h] at hb
  exact False.elim (hl.not_ge (Nat.le_of_dvd hk hb))

end

namespace Perturbation

open Polynomial

variable {R : Type*} [Ring R] (x : R) (y : ℕ → R)
    (h : ∀ i, x*y i = y i*x+y (i+1)) (hh : ∀ i, y 0 * y i = y i * y 0)
    {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0)

def line := C x + C (y 0) * X

theorem line_degree : (line x y).natDegree ≤ 1 := by
  unfold line
  exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by simpa using (natDegree_X_le : (X : Polynomial R).natDegree ≤ 1)))

def mark : ℕ → Polynomial R → Polynomial R
  | 0,z => -derivative z
  | i+1,z => C (y i) * z

include h hh in
theorem mark_rule (i : ℕ) (z : Polynomial R) :
    line x y * mark y i z = mark y i (line x y * z) + mark y (i+1) z := by
  cases i with
  | zero =>
    have he : derivative (line x y) = C (y 0) := by simp [line,derivative_mul]
    rw [mark,mark,mark,derivative_mul,he,mul_neg,neg_add_rev,neg_add_cancel_right]
  | succ i =>
    have he : line x y * C (y i) = C (y i) * line x y + C (y (i+1)) := by
      rw [line,add_mul,mul_add,mul_assoc,X_mul,← mul_assoc,← map_mul,← map_mul,h,hh,map_add,map_mul,map_mul,
        mul_assoc,add_right_comm]
    rw [mark,mark,mark,← mul_assoc,he,add_mul,mul_assoc]

include h hh hp hz in
theorem differential : derivative (line x y ^ p) = C (y (p-1)) := by
  let U : Polynomial R →+ Polynomial R := AddMonoidHom.mulLeft (line x y)
  have he (n) (z : Polynomial R) : U^[n] z = line x y ^ n * z := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,pow_succ',mul_assoc]; rfl
  have hb (z : Polynomial R) : p • z = 0 := by rw [nsmul_eq_mul,← map_natCast C,hz,map_zero,zero_mul]
  have ha := prime_rule U U (mark y) (mark_rule x y h hh) hp hb 1
  rw [he,he,mul_one,mark,derivative_one,neg_zero,mul_zero,mark] at ha
  have hm : mark y p 1 = C (y (p-1)) := by
    cases p with
    | zero => exact (hp.ne_zero rfl).elim
    | succ n => simp [mark]
  rw [hm] at ha
  exact neg_add_eq_zero.mp ha.symm

def evaluate (a : R) (ha : ∀ z : R, Commute z a) : Polynomial R →+* R :=
  eval₂RingHom' (RingHom.id R) a ha

include h hh hp hz in
theorem formula : (x + y 0)^p = x^p + y (p-1) + (y 0)^p := by
  let P := line x y ^ p
  have hd : derivative P = C (y (p-1)) := differential x y h hh hp hz
  have ha : P.coeff 0 = x^p := by
    rw [coeff_zero_eq_eval_zero]
    change evaluate 0 (fun a => Commute.zero_right a) P = _
    rw [show P = line x y ^ p from rfl,map_pow]
    simp [evaluate,line]
  have hb : P.coeff p = (y 0)^p := by
    have he := coeff_pow_of_natDegree_le (m := p) (line_degree x y)
    simpa [P,line] using he
  have hc : P.coeff 1 = y (p-1) := by
    simpa [coeff_derivative] using congrArg (fun A : Polynomial R => A.coeff 0) hd
  have hg {k : ℕ} (hk : 1 < k) (hl : k < p) : P.coeff k = 0 := by
    have he := congrArg (fun A : Polynomial R => A.coeff (k-1)) hd
    rw [coeff_derivative,coeff_C_of_ne_zero (by omega : k-1 ≠ 0),Nat.sub_add_cancel hk.le] at he
    apply cancel_small hp (by omega) hl (by rw [nsmul_eq_mul,hz,zero_mul])
    simpa only [nsmul_eq_mul',← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hk.le] using he
  have hm : P = C (x^p) + monomial 1 (y (p-1)) + monomial p ((y 0)^p) := by
    have hl := hp.two_le
    ext k
    simp only [coeff_add,coeff_C,coeff_monomial]
    by_cases h₀ : k = 0
    · subst k; simp [ha,hp.ne_zero]
    by_cases h₁ : k = 1
    · subst k; simp [hc,hp.ne_one]
    by_cases h₂ : k = p
    · subst k; simp [hb,h₀,Ne.symm h₁]
    simp only [h₀,Ne.symm h₁,Ne.symm h₂,↓reduceIte,zero_add]
    rcases lt_or_gt_of_ne h₂ with ht | ht
    · exact hg (by omega) ht
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by
      simpa using natDegree_pow_le_of_le p (line_degree x y)) ht)
  have he := congrArg (evaluate 1 (fun a => Commute.one_right a)) hm
  simp only [P,line,map_pow,map_add,map_mul] at he
  simpa [evaluate] using he

end Perturbation

end SharpPeriods.Arithmetic

end

/-!
## Prime powers of sums of differential operators

Commuting perturbations and their successive
commutators with the derivative contribute
independently to the prime power.
-/

noncomputable section

set_option autoImplicit false

open Finset Function

namespace SharpPeriods.Arithmetic.Perturbation

variable {R ι : Type*} [Ring R] {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0)

include hp hz in
theorem sum_formula (x : R) (y : ι → ℕ → R)
    (h : ∀ j i, x*y j i = y j i*x+y j (i+1)) (hh : ∀ a b i, y a 0 * y b i = y b i * y a 0)
    (s : Finset ι) :
    (x + ∑ j ∈ s, y j 0)^p = x^p + ∑ j ∈ s, (y j (p-1) + (y j 0)^p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    let u := ∑ j ∈ s, y j 0
    have he (i) : (x+u)*y a i = y a i*(x+u)+y a (i+1) := by
      have hg : u*y a i = y a i*u := by simp only [u,sum_mul,mul_sum,hh _ a i]
      rw [add_mul,h,hg,mul_add,add_right_comm]
    rw [sum_insert ha,sum_insert ha,add_comm (y a 0),← add_assoc,
      formula (x+u) (y a) he (hh a a) hp hz,ih]
    ac_rfl

include hp hz in
theorem sum_prime (y : ι → R) (h : ∀ i j, Commute (y i) (y j)) (s : Finset ι) :
    (∑ j ∈ s, y j)^p = ∑ j ∈ s, (y j)^p := by
  let f := fun i k => if k=0 then y i else 0
  have ha (j i) : (0:R)*f j i = f j i*0+f j (i+1) := by simp [f]
  have he (a b i) : f a 0 * f b i = f b i * f a 0 := by
    by_cases hi : i = 0
    · simpa [f,hi] using (h a b).eq
    simp [f,hi]
  simpa [f,hp.ne_zero,Nat.sub_ne_zero_of_lt hp.one_lt] using sum_formula hp hz 0 f ha he s

include hp hz in
theorem sum_prime_pow (y : ι → R) (h : ∀ i j, Commute (y i) (y j)) (s : Finset ι) (k : ℕ) :
    (∑ j ∈ s, y j)^(p^k) = ∑ j ∈ s, (y j)^(p^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ p,pow_mul,ih]
    exact sum_prime hp hz _ (fun i j => (h i j).pow_pow _ _) s

end SharpPeriods.Arithmetic.Perturbation