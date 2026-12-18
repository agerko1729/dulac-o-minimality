module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Counting solutions with pure leading powers

Given equations `xᵢ ^ N = Qᵢ(x)` with `deg Qᵢ < N`, every finite
sample of distinct solutions supports at most `N ^ m` independent
functions. Indeed, polynomials interpolate arbitrary data on that
sample, and the equations reduce every monomial to a combination
of monomials with all exponents less than `N`.

This algebraic step in the dimension-zero case of Lemma 2.1 works
over any field. Finiteness of the solution set is part of the result.
-/

namespace SharpLN.PolyGrid

open MvPolynomial

set_option autoImplicit false

noncomputable section

variable {K : Type*} [Field K] {m N : ℕ} {ι : Type*}

/-- The value of a monomial at all points of a sample. -/
def mon (x : ι → Fin m → K) (a : Fin m → ℕ) (r : ι) : K :=
  ∏ i, x r i ^ a i

def weight (a : Fin m → ℕ) : ℕ := ∑ i, a i

def grid (x : ι → Fin m → K) (N : ℕ) (a : Fin m → Fin N) : ι → K :=
  mon x (fun i => (a i).val)

theorem weight_add (a b : Fin m → ℕ) : weight (a+b) = weight a + weight b :=
  Finset.sum_add_distrib

theorem mon_add (x : ι → Fin m → K) (a b : Fin m → ℕ) (r : ι) :
    mon x (a+b) r = mon x a r * mon x b r := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem weight_le {p : MvPolynomial (Fin m) K} {a : Fin m →₀ ℕ} (ha : a ∈ p.support) :
    weight a ≤ p.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

/-- One reduction when any exponent is at least `N`. The old
degree drops strictly for every monomial on the right. -/
theorem reduce (x : ι → Fin m → K) (i : Fin m) (p : MvPolynomial (Fin m) K)
    (he : ∀ r, x r i ^ N = eval (x r) p)
    (a : Fin m → ℕ) (ha : N ≤ a i) :
    ∃ b : Fin m → ℕ, weight a = weight b + N ∧
      mon x a = ∑ t ∈ p.support, p.coeff t • mon x (b + (t : Fin m → ℕ)) := by
  classical
  let c : Fin m → ℕ := fun j => if j = i then N else 0
  let b := a - c
  have h : a = b + c := by
    funext j
    change a j = a j - c j + c j
    exact (Nat.sub_add_cancel (show c j ≤ a j by
      by_cases hj : j = i
      · simpa [c, hj] using ha
      · simp [c, hj])).symm
  refine ⟨b, ?_, ?_⟩
  · rw [h, weight_add]
    simp [weight, c]
  funext r
  have hc : mon x c r = x r i ^ N := by
    simp [mon, c, pow_ite]
  rw [h, mon_add, hc, he r, eval_eq', Finset.mul_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.smul_apply, smul_eq_mul, mon_add, mul_left_comm]
  rfl

/-- Reduction on total weight terminates, without any assumption
on the number of solutions. -/
theorem mon_mem (x : ι → Fin m → K) (Q : Fin m → MvPolynomial (Fin m) K)
    (hd : ∀ i, (Q i).totalDegree < N)
    (he : ∀ r i, x r i ^ N = eval (x r) (Q i)) (a : Fin m → ℕ) :
    mon x a ∈ Submodule.span K (Set.range (grid x N)) := by
  classical
  let V := Submodule.span K (Set.range (grid x N))
  suffices ∀ k a, weight a = k → mon x a ∈ V from this _ a rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a hk
    by_cases h : ∀ i, a i < N
    · exact Submodule.subset_span ⟨fun i => ⟨a i, h i⟩, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨b, hb, ha⟩ := reduce x i (Q i) (fun r => he r i) a (le_of_not_gt hi)
    rw [ha]
    apply V.sum_mem
    intro t ht
    apply V.smul_mem
    have hsmall := (weight_le ht).trans_lt (hd i)
    refine ih (weight (b + (t : Fin m → ℕ))) ?_ _ rfl
    rw [weight_add, ← hk, hb]
    exact Nat.add_lt_add_left hsmall _

theorem eval_mem (x : ι → Fin m → K) (Q : Fin m → MvPolynomial (Fin m) K)
    (hd : ∀ i, (Q i).totalDegree < N)
    (he : ∀ r i, x r i ^ N = eval (x r) (Q i)) (p : MvPolynomial (Fin m) K) :
    (fun r => eval (x r) p) ∈ Submodule.span K (Set.range (grid x N)) := by
  have h : (fun r => eval (x r) p) = ∑ t ∈ p.support, p.coeff t • mon x t := by
    funext r
    simp only [eval_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon]
  rw [h]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (mon_mem x Q hd he t)

/-- A normalized linear factor separates two distinct points. -/
theorem separate {x y : Fin m → K} (h : x ≠ y) :
    ∃ p : MvPolynomial (Fin m) K, eval x p = 1 ∧ eval y p = 0 := by
  have hex : ∃ i, x i ≠ y i := by
    by_contra! he
    exact h (funext he)
  obtain ⟨i, hi⟩ := hex
  exact ⟨(X i - C (y i)) * C (x i - y i)⁻¹, by simp [sub_ne_zero.mpr hi], by simp⟩

/-- Products of separating factors interpolate point indicators. -/
theorem indicator [Fintype ι] [DecidableEq ι] (x : ι → Fin m → K)
    (hinj : Function.Injective x) (r : ι) :
    ∃ p : MvPolynomial (Fin m) K, ∀ t, eval (x t) p = if t = r then 1 else 0 := by
  classical
  have hs (j : ι) : ∃ p : MvPolynomial (Fin m) K,
      eval (x r) p = 1 ∧ (j ≠ r → eval (x j) p = 0) := by
    by_cases hj : j = r
    · exact ⟨1, map_one _, fun h => (h hj).elim⟩
    obtain ⟨p, hp, hq⟩ := separate (hinj.ne (Ne.symm hj))
    exact ⟨p, hp, fun _ => hq⟩
  choose p h₁ h₂ using hs
  refine ⟨∏ j, p j, fun t => ?_⟩
  rw [map_prod]
  by_cases ht : t = r
  · simp [ht, h₁]
  · rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (h₂ t ht)

theorem interpolate [Fintype ι] (x : ι → Fin m → K) (hinj : Function.Injective x)
    (y : ι → K) : ∃ p : MvPolynomial (Fin m) K, ∀ t, eval (x t) p = y t := by
  classical
  choose p hp using fun j => indicator x hinj j
  exact ⟨∑ j, C (y j) * p j, fun t => by simp [map_sum, hp, mul_ite]⟩

/-- The degree and the point count are independent of all coefficients. -/
theorem sample [Fintype ι] (x : ι → Fin m → K) (hinj : Function.Injective x)
    (Q : Fin m → MvPolynomial (Fin m) K) (hd : ∀ i, (Q i).totalDegree < N)
    (he : ∀ r i, x r i ^ N = eval (x r) (Q i)) : Fintype.card ι ≤ N^m := by
  have ht : Submodule.span K (Set.range (grid x N)) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨p, hp⟩ := interpolate x hinj y
    rw [← funext hp]
    exact eval_mem x Q hd he p
  simpa using finrank_le_of_span_eq_top ht

/-- A pure-power system with lower-degree right sides has at most
`N ^ m` distinct solutions. The empty system is included. -/
theorem count (Q : Fin m → MvPolynomial (Fin m) K) (hd : ∀ i, (Q i).totalDegree < N) :
    Set.encard {x : Fin m → K | ∀ i, x i ^ N = eval x (Q i)} ≤ (↑(N^m) : ℕ∞) := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro k hk
  obtain ⟨x, he, hx⟩ := (Set.le_encard_iff_exists_fin_injective _ k).mp hk
  exact Nat.cast_le.mpr (by simpa using sample x hx Q hd he)

end

end SharpLN.PolyGrid
