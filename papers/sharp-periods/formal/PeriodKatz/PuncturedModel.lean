module

public import PeriodGeometry.AlgebraicDerivative

@[expose] public section

/-!
# Inverting the parameter in an arithmetic model

For large primes, divisibility on the punctured
model implies divisibility on the unpunctured model.
Indeed the integer torsion in the special fiber
admits a common annihilator by Noetherianity.
-/

noncomputable section

set_option autoImplicit false

open Set Filter

namespace SharpPeriods.Arithmetic

variable {R K : Type*} [CommRing R] [Field K]

def torsion (I : Ideal R) : Ideal R where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ (n:R)*x ∈ I}
  zero_mem' := ⟨1,one_pos,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    refine ⟨m*n,mul_pos hm hn,?_⟩
    rw [Nat.cast_mul,mul_add,mul_assoc,mul_assoc,mul_left_comm _ _ x]
    exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)
  smul_mem' := by
    rintro c x ⟨n,hn,hx⟩
    refine ⟨n,hn,?_⟩
    rw [smul_eq_mul,mul_left_comm]
    exact I.mul_mem_left _ hx

theorem torsion_exponent [IsNoetherianRing R] (I : Ideal R) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ torsion I, (n:R)*x ∈ I := by
  have ht : (torsion I).FG := IsNoetherian.noetherian _
  obtain ⟨m,f,hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp ht
  have hh (i) : ∃ n : ℕ, 0 < n ∧ (n:R)*f i ∈ I := by
    change f i ∈ torsion I
    rw [← hf]; exact Submodule.subset_span (mem_range_self _)
  choose k hk he using hh
  let n := ∏ i, k i
  refine ⟨n,Finset.prod_pos (fun i _ => hk i),fun x hx => ?_⟩
  rw [← hf] at hx
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨u,hu⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    rw [show n = k i*u from hu,Nat.cast_mul,mul_comm (k i:R),mul_assoc]
    exact I.mul_mem_left _ (he i)
  | zero => simp
  | add x y _ _ ih ih' => rw [mul_add]; exact I.add_mem ih ih'
  | smul a x _ ih => rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left _ ih

theorem cancel_prime [IsNoetherianRing R] (I : Ideal R) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : R, (p:R)*x ∈ I → x ∈ I := by
  obtain ⟨n,hn,he⟩ := torsion_exponent I
  filter_upwards [eventually_gt_atTop n] with p hp hpr x hx
  have hg := he x ⟨p,hpr.pos,hx⟩
  let f := Ideal.Quotient.mk I
  have hm (k : ℕ) (hk : (k:R)*x ∈ I) : k • f x = 0 := by
    rw [nsmul_eq_mul,← map_natCast f,← map_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact hk
  exact Ideal.Quotient.eq_zero_iff_mem.mp (cancel_small hpr hn hp (hm p hx) (hm n hg))

variable (A : Subring K) (t : A)

def away : Subring K where
  carrier := {x | ∃ k : ℕ, (t:K)^k*x ∈ A}
  zero_mem' := ⟨0,by simp⟩
  one_mem' := ⟨0,by simp⟩
  neg_mem' := by rintro x ⟨k,hk⟩; exact ⟨k,by rw [mul_neg]; exact A.neg_mem hk⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_add,mul_assoc,mul_assoc,mul_left_comm _ _ x]
    exact A.add_mem (A.mul_mem (A.pow_mem t.2 _) hm) (A.mul_mem (A.pow_mem t.2 _) hn)
  mul_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact A.mul_mem hm hn

theorem into_away : A ≤ away A t := fun _ hx => ⟨0,by rwa [pow_zero,one_mul]⟩

theorem inv_away (ht : (t:K) ≠ 0) : (t:K)⁻¹ ∈ away A t := ⟨1,by rw [pow_one,mul_inv_cancel₀ ht]; exact A.one_mem⟩

theorem away_le {B : Subring K} (ht : (t:K) ≠ 0) (h : A ≤ B) (hi : (t:K)⁻¹ ∈ B) : away A t ≤ B := by
  rintro x ⟨k,hk⟩
  have hm := B.mul_mem (B.pow_mem hi k) (h hk)
  rwa [inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),one_mul] at hm

def Contracts (p : ℕ) := ∀ x ∈ A, ∀ y ∈ away A t, x = (p:K)*y → y ∈ A

theorem contracts (h : Generated A) (ht : (t:K) ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → Contracts A t p := by
  let := h.noetherian
  filter_upwards [cancel_prime (Ideal.span {t})] with p hp hpr x hx y hy he
  obtain ⟨k,hk⟩ := hy
  induction k with
  | zero => rwa [pow_zero,one_mul] at hk
  | succ k ih =>
    apply ih
    let z : A := ⟨_,hk⟩
    have hu : t ∣ (p:A)*z := by
      refine ⟨t^k*⟨x,hx⟩,Subtype.ext ?_⟩
      change (p:K)*((t:K)^(k+1)*y) = (t:K)*((t:K)^k*x)
      rw [he,pow_succ']
      ring
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (hp hpr z (Ideal.mem_span_singleton.mpr hu))
    have hu' : (t:K)^k*y = u := by
      apply mul_left_cancel₀ ht
      rw [← mul_assoc,← pow_succ']
      exact congrArg Subtype.val hu
    rw [hu']; exact u.2

end SharpPeriods.Arithmetic