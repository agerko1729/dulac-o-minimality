module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PeriodNil.Symbol

@[expose] public section

/-!
# Applying the box and Euler power identities to individual rows
-/

namespace SharpPeriods.Nil

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The falling factorial in a ring killed by a prime
-/

section Falling

namespace Weyl

variable {R : Type} [Ring R] {p : ℕ} {a b : R}

theorem freshman (hp : p.Prime) (hz : (p : R) = 0) (h : Commute a b) :
    (a+b)^p = a^p+b^p := by
  rw [h.add_pow_prime_eq hp,hz]
  simp

theorem nat_fixed (hp : p.Prime) (hz : (p : R) = 0) (k : ℕ) : (k:R)^p = k := by
  induction k with
  | zero => simp [hp.ne_zero]
  | succ k ih => rw [Nat.cast_succ,freshman hp hz (Nat.cast_commute k 1),ih,one_pow]

theorem sum_power {I : Type} (hp : p.Prime) (hz : (p : R) = 0) (f : I → R)
    (h : ∀ i j, Commute (f i) (f j)) (s : Finset I) : (∑ i ∈ s, f i)^p = ∑ i ∈ s, f i^p := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.ne_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,freshman hp hz (Commute.sum_right s f _ (fun j _ => h i j)),ih]

open Polynomial

theorem falling_prime (hp : p.Prime) : descPochhammer (ZMod p) p = X^p-X := by
  have : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  let P := descPochhammer F p
  let Q := (X : Polynomial F)^p
  have hm : P.Monic := monic_descPochhammer F p
  have hn : Q.Monic := monic_X_pow p
  have hd : P.degree = p := by rw [degree_eq_natDegree hm.ne_zero,descPochhammer_natDegree]
  have he : Q.degree = p := degree_X_pow p
  have hl : (Q-P).natDegree < p := by
    by_cases h : Q-P = 0
    · simp [h,hp.pos]
    exact (natDegree_lt_iff_degree_lt h).mpr
      ((degree_sub_lt_left (he.trans hd.symm) hn.ne_zero (hn.trans hm.symm)).trans_eq he)
  have hu : Q-P = X := by
    refine eq_of_natDegree_lt_card_of_eval_eq (Q-P) X (f := id) Function.injective_id ?_ ?_
    · intro x
      change (Q-P).eval x = X.eval x
      rw [eval_sub,eval_X_pow,eval_X,← ZMod.natCast_zmod_val x]
      rw [nat_fixed hp (CharP.cast_eq_zero F p),descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr x.val_lt,Nat.cast_zero,sub_zero]
    rw [natDegree_X,ZMod.card]
    exact max_lt hl hp.one_lt
  change P = Q-X
  rw [← hu,sub_sub_cancel]

theorem falling (hp : p.Prime) (hz : (p : R) = 0) (y : R) :
    (descPochhammer R p).eval y = y^p-y := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  let f := ZMod.castHom (dvd_refl p) R
  rw [← descPochhammer_map f,falling_prime hp,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,eval_sub,eval_X_pow,eval_X]

end Weyl

end Falling

/-!
## The central part of an Euler operator
-/

section WeylRec

namespace Weyl

variable {R : Type} [Ring R] {p : ℕ} {x t : R}

theorem shift (h : t*x = x*t+1) (k : ℕ) : t^k*(x*t) = (x*t+k)*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc t,mul_add,← mul_assoc t x,h,
      ← (Nat.cast_commute k t).eq,← add_mul,Nat.cast_succ,← mul_assoc]
    rw [add_assoc,add_comm (1:R)]

theorem descend (h : t*x = x*t+1) (k : ℕ) :
    (descPochhammer R k).eval (x*t) = x^k*t^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : t^k*(x*t-k) = x*t*t^k := by
      rw [mul_sub,shift h,add_mul,← (Nat.cast_commute k (t^k)).eq,add_sub_cancel_right]
    rw [descPochhammer_succ_eval,ih,mul_assoc,he,pow_succ x,pow_succ' t]
    simp only [mul_assoc]

theorem euler_power (hp : p.Prime) (hz : (p : R) = 0) (h : t*x = x*t+1) :
    (x*t)^p-x*t = x^p*t^p :=
  (falling hp hz _).symm.trans (descend h p)

variable {I : Type} [Fintype I] {X T : I → R}

structure Relations (X T : I → R) : Prop where
  position : ∀ i j, Commute (X i) (X j)
  derivative : ∀ i j, Commute (T i) (T j)
  disjoint : ∀ i j, i ≠ j → Commute (T i) (X j)
  diagonal : ∀ i, T i*X i = X i*T i+1

omit [Fintype I] in
theorem Relations.components (h : Relations X T) (i j : I) : Commute (X i*T i) (X j*T j) := by
  by_cases he : i = j
  · subst j; exact Commute.refl _
  exact ((h.position _ _).mul_right (h.disjoint _ _ (Ne.symm he)).symm).mul_left
    ((h.disjoint _ _ he).mul_right (h.derivative _ _))

def euler (w : I → ℕ) (X T : I → R) := ∑ i, (w i:R)*(X i*T i)

theorem Relations.euler (h : Relations X T) (hp : p.Prime) (hz : (p : R) = 0) (w : I → ℕ) :
    Weyl.euler w X T^p-Weyl.euler w X T = Weyl.euler w (fun i => X i^p) (fun i => T i^p) := by
  let y i := (w i:R)*(X i*T i)
  have hc (i j) : Commute (y i) (y j) :=
    (Nat.cast_commute _ _).mul_left ((Nat.cast_commute _ _).symm.mul_right (h.components i j))
  change (∑ i, y i)^p-(∑ i, y i) = _
  rw [sum_power hp hz y hc,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show y i = (w i:R)*(X i*T i) from rfl,(Nat.cast_commute (w i) (X i*T i)).mul_pow,
    nat_fixed hp hz,← mul_sub,euler_power hp hz (h.diagonal i)]

end Weyl

end WeylRec

/-!
## Applying the box and Euler power identities to individual rows
-/

section WeylAction

namespace Weyl

variable {V I : Type} [AddCommGroup V] {p : ℕ}

abbrev Op (V : Type) [AddCommGroup V] := AddMonoid.End V

theorem apply_mul (a b : Op V) (v : V) : (a*b) v = a (b v) := rfl

theorem apply_add (a b : Op V) (v : V) : (a+b) v = a v + b v := rfl

theorem apply_sub (a b : Op V) (v : V) : (a-b) v = a v - b v := rfl

theorem apply_zero (v : V) : (0 : Op V) v = 0 := rfl

theorem power_zero {a : Op V} {v : V} (h : a v = 0) (hp : p ≠ 0) : (a^p) v = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [pow_succ,apply_mul,h,map_zero]

theorem raised {a b : Op V} {v : V} (h : Commute a b) (he : a v = b v) (n : ℕ) :
    (a^n) v = (b^n) v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,apply_mul,he,← apply_mul,(h.pow_left n).eq,apply_mul,ih,← apply_mul,pow_succ']

variable {X T : I → Op V} {v : V}

theorem Relations.box (h : Relations X T) (i j k t : I)
    (hv : (T i*T j) v = (T k*T t) v) (p : ℕ) : (T i^p*T j^p) v = (T k^p*T t^p) v := by
  rw [← (h.derivative i j).mul_pow,← (h.derivative k t).mul_pow]
  exact raised (((h.derivative i k).mul_right (h.derivative i t)).mul_left
    ((h.derivative j k).mul_right (h.derivative j t))) hv p

theorem Relations.scaled [Fintype I] (h : Relations X T) (hp : p.Prime) (hz : (p : Op V) = 0)
    (w : I → ℕ) (c : ℕ) (he : (2 * Weyl.euler w X T + (c:Op V)) v = 0)
    (h₂ : ∀ y : V, (2:Op V) y = 0 → y = 0) :
    Weyl.euler w (fun i => X i^p) (fun i => T i^p) v = 0 := by
  let A := Weyl.euler w X T
  let B := (2:Op V)*A+(c:Op V)
  have hn : (B^p-B) v = 0 := by rw [apply_sub,power_zero (show B v = 0 from he) hp.ne_zero,he,sub_zero]
  have ht : B^p-B = 2*(A^p-A) := by
    unfold B
    rw [freshman hp hz (Nat.cast_commute c _).symm,nat_fixed hp hz,add_sub_add_right_eq_sub]
    have hh : Commute (2:Op V) A := Nat.cast_commute 2 A
    have hy : (2:Op V)^p = 2 := nat_fixed hp hz 2
    rw [hh.mul_pow,hy,mul_sub]
  rw [ht,apply_mul] at hn
  rw [← h.euler hp hz]
  exact h₂ _ hn

end Weyl

end WeylAction

end
end SharpPeriods.Nil
