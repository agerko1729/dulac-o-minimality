module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One-variable rational instances of Theorem 4.1

If the chain and coordinate are rational with a common denominator,
one can count complex zeros with analytic multiplicity by clearing
that denominator. No lower bound on its values is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.RationalZeros

open Polynomial Finset
open scoped Topology

variable {ι : Type*}

/-- The entries may include the independent variable itself, by
taking one numerator equal to `X * Q`. -/
noncomputable def test (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (fun i => (R i).eval z / Q.eval z) p

/-- Multiply by the common denominator raised to the test degree. -/
noncomputable def cleared (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ p.support, C (p.coeff m) * (∏ i ∈ m.support, R i ^ m i) *
    Q ^ (p.totalDegree - ∑ i ∈ m.support, m i)

theorem cleared_eval (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) {z : ℂ} (hz : Q.eval z ≠ 0) :
    (cleared p R Q).eval z = test p R Q z * Q.eval z ^ p.totalDegree := by
  classical
  unfold test cleared
  rw [Polynomial.eval_finsetSum, MvPolynomial.eval_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : (∑ i ∈ m.support, m i) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_pow]
  simp_rw [Polynomial.eval_pow, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    pow_sub₀ _ hz hle]
  ring

theorem cleared_degree (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) {B : ℕ} (hR : ∀ i, (R i).natDegree ≤ B) (hQ : Q.natDegree ≤ B) :
    (cleared p R Q).natDegree ≤ p.totalDegree * B := by
  classical
  unfold cleared
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  let k := ∑ i ∈ m.support, m i
  have hk : k ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  have hpow (A : Polynomial ℂ) (hA : A.natDegree ≤ B) (e : ℕ) :
      (A ^ e).natDegree ≤ e * B :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left e hA)
  have hprod : (∏ i ∈ m.support, R i ^ m i).natDegree ≤ k * B := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [show k * B = ∑ i ∈ m.support, m i * B from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun i _ => hpow (R i) (hR i) (m i)
  calc
    _ ≤ (C (p.coeff m) * ∏ i ∈ m.support, R i ^ m i).natDegree +
      (Q ^ (p.totalDegree - k)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ k * B + (p.totalDegree - k) * B :=
      Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _ |>.trans hprod) (hpow Q hQ _)
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hk]

/-- Isolation is in the ambient plane, including for points on either
edge of a closed annulus. -/
def isolatedZeros (K : Set ℂ) (f : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ K ∧ f z = 0 ∧ ∀ᶠ w in 𝓝[≠] z, f w ≠ 0}

/-- At an isolated zero the analytic order is finite and equals the
algebraic root multiplicity in the cleared polynomial. -/
theorem isolated_order (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) {K : Set ℂ} {z : ℂ}
    (hz : z ∈ isolatedZeros K (test p R Q)) (hQ : Q.eval z ≠ 0) :
    z ∈ (cleared p R Q).roots ∧ AnalyticAt ℂ (test p R Q) z ∧
      analyticOrderAt (test p R Q) z = (cleared p R Q).rootMultiplicity z := by
  let N := cleared p R Q
  let D (w : ℂ) := Q.eval w ^ p.totalDegree
  have ha (A : Polynomial ℂ) : AnalyticAt ℂ (fun w => A.eval w) z :=
    AnalyticOnNhd.eval_polynomial A z (Set.mem_univ _)
  have hD : AnalyticAt ℂ D z := (ha Q).pow p.totalDegree
  have hne : D z ≠ 0 := pow_ne_zero _ hQ
  have heval : test p R Q =ᶠ[𝓝 z] fun w => N.eval w / D w := by
    filter_upwards [(ha Q).continuousAt.eventually_ne hQ] with w hw
    exact (eq_div_iff (pow_ne_zero _ hw)).mpr (cleared_eval p R Q hw).symm
  have han : AnalyticAt ℂ (test p R Q) z := ((ha N).div hD hne).congr heval.symm
  have hN : N ≠ 0 := by
    intro he
    obtain ⟨w, hw, hw'⟩ := (hz.2.2.and (heval.filter_mono nhdsWithin_le_nhds)).exists
    exact hw (by simpa [he] using hw')
  have hzN : z ∈ N.roots := (Polynomial.mem_roots hN).mpr (by
    change (cleared p R Q).eval z = 0
    rw [cleared_eval p R Q hQ, hz.2.1, zero_mul])
  refine ⟨hzN, han, han.analyticOrderAt_eq_natCast.mpr ?_⟩
  obtain ⟨A, hA, hnA⟩ := N.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hN z
  have hA0 : A.eval z ≠ 0 := fun h => hnA (dvd_iff_isRoot.mpr h)
  refine ⟨fun w => A.eval w / D w, (ha A).div hD hne, div_ne_zero hA0 hne, ?_⟩
  filter_upwards [heval] with w hw
  have hfac := congrArg (fun q : Polynomial ℂ => q.eval w) hA
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hfac
  rw [hw, hfac, smul_eq_mul, mul_div_assoc]

/-- All isolated zeros in `K` form a finite set and their total
analytic multiplicity is at most `d * B`. The set `K` may be the
entire complement of the poles. This includes identically zero tests. -/
theorem rational_zero_bound (p : MvPolynomial ι ℂ) (R : ι → Polynomial ℂ)
    (Q : Polynomial ℂ) (K : Set ℂ) (d B : ℕ)
    (hd : p.totalDegree ≤ d) (hR : ∀ i, (R i).natDegree ≤ B)
    (hQ : Q.natDegree ≤ B) (hpoles : ∀ z ∈ K, Q.eval z ≠ 0) :
    ∃ s : Finset ℂ, (s : Set ℂ) = isolatedZeros K (test p R Q) ∧
      ∑ z ∈ s, analyticOrderAt (test p R Q) z ≤ (↑(d * B) : ℕ∞) := by
  classical
  let N := cleared p R Q
  let Z := isolatedZeros K (test p R Q)
  have hsub : Z ⊆ (N.roots.toFinset : Set ℂ) := by
    intro z hz
    exact Multiset.mem_toFinset.mpr (isolated_order p R Q hz (hpoles z hz.1)).1
  have hfin : Z.Finite := N.roots.toFinset.finite_toSet.subset hsub
  refine ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩
  have hcount (z : ℂ) (hz : z ∈ hfin.toFinset) :
      analyticOrderAt (test p R Q) z = ↑(N.roots.count z) := by
    have hm := hfin.mem_toFinset.mp hz
    rw [Polynomial.count_roots]
    exact (isolated_order p R Q hm (hpoles _ hm.1)).2.2
  have ht : ∑ z ∈ hfin.toFinset, N.roots.count z ≤ d * B := calc
    _ ≤ ∑ z ∈ N.roots.toFinset, N.roots.count z :=
      Finset.sum_le_sum_of_subset (fun _ hz => hsub (hfin.mem_toFinset.mp hz))
    _ = N.roots.card := Multiset.sum_count_eq_card (fun _ hz => Multiset.mem_toFinset.mpr hz)
    _ ≤ N.natDegree := Polynomial.card_roots' N
    _ ≤ p.totalDegree * B := cleared_degree p R Q hR hQ
    _ ≤ d * B := Nat.mul_le_mul_right B hd
  rw [Finset.sum_congr rfl hcount, ← Nat.cast_sum]
  exact Nat.cast_le.mpr ht

/-- The independent coordinate and the bounded reciprocal coordinate
in the augmented embedding of §4.1. -/
noncomputable def reciprocalTest (a : ℝ) (p : MvPolynomial Bool ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (fun i => if i then z else (a : ℂ) / z) p

/-- The reciprocal is a bounded Euler chain on the enlarged annulus.
Its differential rule has degree and coefficient norm one. -/
theorem reciprocal_euler (a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ)
    {z : ℂ} (hz : a / ρ < ‖z‖) :
    ‖(a : ℂ) / z‖ < ρ ∧
    HasDerivAt (fun t : ℂ => (a : ℂ) / t) (-(a : ℂ) / z^2) z ∧
    z * (-(a : ℂ) / z^2) = -((a : ℂ) / z) := by
  have hpos := (div_pos ha hρ).trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_lt_iff₀ hpos]
    rwa [div_lt_iff₀ hρ, mul_comm] at hz
  · simpa using (hasDerivAt_const z (a : ℂ)).fun_div (hasDerivAt_id z) hz0
  · field_simp

/-- An actual modulus-uniform case of Theorem 4.1, including the
circle when `a = 1`. The bound does not involve `a`. -/
theorem reciprocal_annulus (a : ℝ) (ha : 0 < a) (p : MvPolynomial Bool ℂ)
    (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∃ s : Finset ℂ,
      (s : Set ℂ) = isolatedZeros {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ 1} (reciprocalTest a p) ∧
      ∑ z ∈ s, analyticOrderAt (reciprocalTest a p) z ≤ (↑(2*d) : ℕ∞) := by
  let R : Bool → Polynomial ℂ := fun i => if i then X^2 else C (a : ℂ)
  have heq : reciprocalTest a p = test p R X := by
    funext z
    unfold reciprocalTest test
    apply congrArg (fun f : Bool → ℂ => MvPolynomial.eval f p)
    funext i
    cases i
    · simp [R]
    · by_cases hz : z = 0
      · simp [R, hz]
      · simp [R, pow_two, hz]
  rw [heq, Nat.mul_comm 2 d]
  refine rational_zero_bound p R X _ d 2 hd ?_ (by simp) ?_
  · intro i
    cases i <;> simp [R]
  · intro z hz
    simpa using norm_pos_iff.mp (ha.trans_le hz.1)

end SharpLN.RationalZeros
