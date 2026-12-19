module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Asymptotics
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import PeriodSplit.Twin

@[expose] public section

/-!
# Frobenius invariance forces degree one
-/

namespace SharpPeriods.Split

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Choosing default and exceptional ideals above every large prime
-/

section DefaultIdeal

open NumberField

variable {L : Type} [Field L] [NumberField L] {N : ℕ}

abbrev O (L : Type) [Field L] := RingOfIntegers L

def Large (N p : ℕ) := N ≤ p ∧ p.Prime

structure Pair (L : Type) [Field L] [NumberField L] (N : ℕ) where
  P : ℕ → Ideal (O L)
  Q : ℕ → Ideal (O L)
  primeP : ∀ p, Large N p → (P p).IsPrime
  primeQ : ∀ p, Large N p → (Q p).IsPrime
  normP : ∀ p, Large N p → Ideal.absNorm (P p) = p
  normQ : ∀ p, Large N p → Ideal.absNorm (Q p) = p
  ne : ∀ p, Large N p → P p ≠ Q p

theorem pair (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (P Q : Ideal (O L)),
    P.IsPrime ∧ Q.IsPrime ∧ Nat.card (O L ⧸ P) = p ∧ Nat.card (O L ⧸ Q) = p ∧ P ≠ Q) :
    ∃ N, Nonempty (Pair L N) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hh (p : ℕ) : ∃ P Q : Ideal (O L), Large N p →
      P.IsPrime ∧ Q.IsPrime ∧ Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧ P ≠ Q := by
    by_cases hp : Large N p
    · obtain ⟨P,Q,he⟩ := hN p hp.1 hp.2
      exact ⟨P,Q,fun _ => he⟩
    exact ⟨⊥,⊥,fun h => (hp h).elim⟩
  choose P Q hP using hh
  exact ⟨N,⟨P,Q,fun p h => (hP p h).1,fun p h => (hP p h).2.1,fun p h => (hP p h).2.2.1,
    fun p h => (hP p h).2.2.2.1,fun p h => (hP p h).2.2.2.2⟩⟩

namespace Pair

variable (A : Pair L N) {p q : ℕ}

theorem maximal {I : Ideal (O L)} (h : I.IsPrime) (he : Ideal.absNorm I ≠ 0) : I.IsMaximal :=
  h.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp he)

theorem separate (hp : Large N p) (hq : Large N q) : ¬ A.P p ≤ A.Q q := by
  intro h
  have he := (maximal (A.primeP p hp) ((A.normP p hp).trans_ne hp.2.ne_zero)).eq_of_le (A.primeQ q hq).ne_top h
  have h' : p=q := by simpa [A.normP p hp,A.normQ q hq] using congrArg Ideal.absNorm he
  subst q
  exact A.ne _ hp he

def Avoids (I : Ideal (O L)) := ∀ p, Large N p → ¬ I ≤ A.Q p

theorem avoid (n : ℕ) (hn : n ≠ 0) (hd : ∀ p, p.Prime → p ∣ n → N ≤ p) :
    ∃ I : Ideal (O L), Ideal.absNorm I = n ∧ A.Avoids I := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨⊤,Ideal.absNorm_eq_one_iff.mpr rfl,fun p hp h => (A.primeQ p hp).ne_top (top_unique h)⟩
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd he
    have hq : Large N p := ⟨hd p hp hp',hp⟩
    let t := n/p
    have ht : p*t=n := Nat.mul_div_cancel' hp'
    have ht' : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; exact hn ht.symm
    obtain ⟨I,hI,ha⟩ := ih t (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt) ht'
      (fun q h h' => hd q h (h'.trans (ht ▸ dvd_mul_left t p)))
    refine ⟨A.P p*I,by rw [map_mul,A.normP p hq,hI,ht],fun q hq' hh => ?_⟩
    exact ((A.primeQ q hq').mul_le.mp hh).elim (A.separate hq hq') (ha _ hq')

theorem progressive (k : ℕ) : ∃ I : Ideal (O L), Ideal.absNorm I = N.factorial*k+1 ∧ A.Avoids I := by
  refine A.avoid _ (by omega) fun p hp h => ?_
  by_contra! hn
  have hd : p ∣ N.factorial*k := dvd_mul_of_dvd_left (hp.dvd_factorial.mpr hn.le) _
  exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp h)

end Pair

end DefaultIdeal

/-!
## Counting ideals by replacing a single prime factor
-/

section CountIdeal

open NumberField

variable {L : Type} [Field L] [NumberField L] {N : ℕ}

namespace Pair

variable (A : Pair L N)

def newIdeal (p k : ℕ) := A.Q p*(A.progressive k).choose

theorem norm_new {p : ℕ} (hp : Large N p) (k : ℕ) :
    Ideal.absNorm (A.newIdeal p k) = p*(N.factorial*k+1) := by
  rw [newIdeal,map_mul,A.normQ p hp,(A.progressive k).choose_spec.1]

theorem marked {p q : ℕ} (hp : Large N p) (hq : Large N q) (k : ℕ) :
    A.newIdeal p k ≤ A.Q q ↔ p=q := by
  constructor
  · intro h
    have hl := ((A.primeQ q hq).mul_le.mp h).resolve_right ((A.progressive k).choose_spec.2 q hq)
    have he := (maximal (A.primeQ p hp) ((A.normQ p hp).trans_ne hp.2.ne_zero)).eq_of_le (A.primeQ q hq).ne_top hl
    simpa only [A.normQ p hp,A.normQ q hq] using congrArg Ideal.absNorm he
  rintro rfl
  exact Ideal.mul_le_left

theorem unique {p q k t : ℕ} (hp : Large N p) (hq : Large N q)
    (he : A.newIdeal p k = A.newIdeal q t) : p=q ∧ k=t := by
  have hl : p=q := (A.marked hp hq k).mp (he ▸ (A.marked hq hq t).mpr rfl)
  subst q
  have hh := congrArg Ideal.absNorm he
  rw [A.norm_new hp,A.norm_new hp] at hh
  exact ⟨rfl,mul_left_cancel₀ (Nat.factorial_ne_zero N)
    (add_right_cancel (mul_left_cancel₀ hp.2.ne_zero hh))⟩

theorem norm_small {p X k : ℕ} (hp : Large N p) (hk : k < X/p) :
    Ideal.absNorm (A.newIdeal p k) ≤ (N.factorial+1)*X := by
  have h₁ : p*k ≤ X := (Nat.mul_le_mul_left p hk.le).trans (Nat.mul_div_le X p)
  have h₂ : p ≤ X := by
    by_contra! hh
    rw [Nat.div_eq_of_lt hh] at hk
    exact Nat.not_lt_zero _ hk
  rw [A.norm_new hp]
  calc
    _ = N.factorial*(p*k)+p := by ring
    _ ≤ N.factorial*X+X := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) h₂
    _ = _ := by ring

include A in
theorem count (T : Finset ℕ) (hT : ∀ p ∈ T, Large N p) (X : ℕ) :
    (∑ p ∈ T, X/p) ≤ Nat.card {I : Ideal (O L) // Ideal.absNorm I ≤ (N.factorial+1)*X} := by
  classical
  let J := Σ p : T, Fin (X/p.val)
  let H := {I : Ideal (O L) // Ideal.absNorm I ≤ (N.factorial+1)*X}
  have : Finite H := (Ideal.finite_setOfPred_absNorm_le _).to_subtype
  let f (j : J) : H := ⟨A.newIdeal j.1 j.2, A.norm_small (hT _ j.1.property) j.2.isLt⟩
  have hi : Function.Injective f := by
    rintro ⟨p,k⟩ ⟨q,t⟩ he
    obtain ⟨h₁,h₂⟩ := A.unique (hT _ p.property) (hT _ q.property) (congrArg Subtype.val he)
    have hp : p=q := Subtype.ext h₁
    subst q
    rw [show k=t from Fin.ext h₂]
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := J)] at h
  simpa only [J,Fintype.card_sigma,Fintype.card_fin,Finset.sum_coe_sort] using h

end Pair

end CountIdeal

/-!
## The number field asymptotic bounds the reciprocal sum
-/

section UpperCount

open NumberField

variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem asymptotic_bound {f : ℝ → ℝ} {a : ℝ} (h : Tendsto (fun s => f s / s) atTop (𝓝 a)) :
    ∃ (B : ℕ) (C : ℝ), ∀ t : ℕ, B ≤ t → f t ≤ C*t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (h.eventually_lt_const (lt_add_one a))
  obtain ⟨B,hB⟩ := exists_nat_gt (max 0 b)
  refine ⟨B,a+1,fun t ht => ?_⟩
  have hh : max 0 b < (t:ℝ) := hB.trans_le (Nat.cast_le.mpr ht)
  exact (div_le_iff₀ ((le_max_left ..).trans_lt hh)).mp (le_of_lt (hb t ((le_max_right ..).trans hh.le)))

theorem upper (L : Type) [Field L] [NumberField L] :
    ∃ (B : ℕ) (C : ℝ), ∀ t : ℕ, B ≤ t → (Nat.card {I : Ideal (O L) // Ideal.absNorm I ≤ t}:ℝ) ≤ C*t := by
  obtain ⟨B,C,h⟩ := asymptotic_bound (NumberField.Ideal.tendsto_norm_le_div_atTop L)
  exact ⟨B,C,fun t ht => by simpa only [Nat.cast_le] using h t ht⟩

theorem Pair.reciprocal_le (A : Pair L N) :
    ∃ C : ℝ, ∀ T : Finset ℕ, (∀ p ∈ T, Large N p) → (∑ p ∈ T, 1/(p:ℝ)) ≤ C := by
  obtain ⟨B,C,hB⟩ := upper L
  refine ⟨C*(N.factorial+1:ℕ),fun T ht => ?_⟩
  let X := (B+1)*∏ p ∈ T, p
  have hx : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (ht p hp).2.pos
  have hz : 0 < X := Nat.mul_pos (Nat.succ_pos B) hx
  have hb : B ≤ (N.factorial+1)*X :=
    le_trans ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ hx)) (Nat.le_mul_of_pos_left X (Nat.succ_pos _))
  have hp (p) (h : p ∈ T) : p ∣ X := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id h) (B+1)
  have he : (∑ p ∈ T, 1/(p:ℝ)) * X = ↑(∑ p ∈ T, X/p : ℕ) := by
    rw [Finset.sum_mul,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_div_charZero (hp i hi),div_mul_eq_mul_div,one_mul]
  have hk := (show (↑(∑ p ∈ T, X/p) : ℝ) ≤ _ from Nat.cast_le.mpr (A.count T ht X)).trans (hB _ hb)
  rw [← he,Nat.cast_mul (N.factorial+1) X,← mul_assoc C] at hk
  exact (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hz)).mp hk

end UpperCount

/-!
## A number field cannot have two ideals of norm p for every large prime
-/

section NoTwins

variable {L : Type} [Field L] [NumberField L] {N : ℕ}

set_option maxHeartbeats 600000 in
theorem reciprocal_unbounded (N : ℕ) {C : ℝ} (h : ∀ T : Finset ℕ, (∀ p ∈ T, Large N p) →
    (∑ p ∈ T, 1/(p:ℝ)) ≤ C) : False := by
  classical
  let f (p : ℕ) := 1/(p:ℝ)
  have hf (p : ℕ) : 0 ≤ f p := div_nonneg zero_le_one (Nat.cast_nonneg _)
  let B := C + ∑ p ∈ Finset.range N, f p
  have he (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : (∑ p ∈ T, f p) ≤ B := by
    rw [← Finset.sum_filter_add_sum_filter_not T (fun p => N ≤ p)]
    refine add_le_add (h _ (fun p hp => ⟨(Finset.mem_filter.mp hp).2,hT p (Finset.mem_filter.mp hp).1⟩)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hp => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2)) (fun i _ _ => hf i)
  apply Nat.Primes.not_summable_one_div
  refine summable_of_sum_le (f := fun p : Nat.Primes => 1/(p.val:ℝ)) (c := B) (fun p => hf p.val) ?_
  intro s
  let j : Nat.Primes ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  have hh := he (s.map j) (by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ht
    exact p.property)
  rw [Finset.sum_map] at hh
  exact hh

theorem impossible (A : Pair L N) : False := by
  obtain ⟨_,h⟩ := A.reciprocal_le
  exact reciprocal_unbounded _ h

end NoTwins

/-!
## Frobenius invariance forces degree one
-/

section Fidelity

open NumberField Arithmetic

variable {L K : Type} [Field L] [NumberField L] [Field K] [CharZero K]

/-- Two complex embeddings would remain distinct in a common residual
field, giving distinct ideals of norm `p` for every large prime. -/
theorem rank_one (h : ∀ x : L, Local x) : Module.finrank ℚ L = 1 := by
  have hn : 0 < Module.finrank ℚ L := Module.finrank_pos
  by_contra! he
  have hd : 1 < Fintype.card (L →+* ℂ) := by rw [Embeddings.card]; omega
  obtain ⟨f,g,hfg⟩ := Fintype.one_lt_card_iff.mp hd
  let j := algebraMap (O L) L
  have hu : f.comp j ≠ g.comp j := fun he => hfg (IsFractionRing.ringHom_ext (A := O L)
    (fun t => DFunLike.congr_fun he t))
  obtain ⟨N,⟨A⟩⟩ := pair (twins (f.comp j) (g.comp j) (fun x => (h (j x)).push f)
    (fun x => (h (j x)).push g) hu)
  exact impossible A

def fixedSubfield (K : Type) [Field K] [CharZero K] : IntermediateField ℚ K :=
  (RationalField K).toIntermediateField (by
    intro q
    rw [eq_ratCast, Rat.cast_def]
    exact (RationalField K).div_mem (intCast_mem _ _) (natCast_mem _ _))

theorem Local.rational {z : K} (hz : Local z) : ∃ q : ℚ, z = (q:K) := by
  let M := IntermediateField.adjoin ℚ ({z}:Set K)
  have : FiniteDimensional ℚ M := IntermediateField.adjoin.finiteDimensional hz.algebraic
  have : NumberField M := NumberField.mk
  have hm : M ≤ fixedSubfield K := IntermediateField.adjoin_simple_le_iff.mpr hz
  have h : ∀ x : M, Local x := fun x => Local.pull M.val.toRingHom (hm x.property)
  have he : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp (rank_one h)
  have he' : z ∈ (⊥ : IntermediateField ℚ K) := IntermediateField.adjoin_simple_eq_bot_iff.mp he
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp he'
  exact ⟨q,hq.symm.trans (eq_ratCast _ _)⟩

/-- An element of a finitely generated characteristic-zero domain
fixed by every residual Frobenius at all sufficiently large primes
belongs to the prime field. -/
theorem rational {B : Subring K} {z : B} (hg : Generated B)
    (hf : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (F : Type) [Field F] (g : B →+* F),
      (p : F) = 0 → (g z)^p = g z) : ∃ q : ℚ, (z : K) = (q : K) :=
  (Fixed.local hf hg).rational

end Fidelity

end
end SharpPeriods.Split
