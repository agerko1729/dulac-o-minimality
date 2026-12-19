module

public import SharpLN.ComplexPolynomialReal
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Common denominators in several variables

A polynomial test of degree at most `d` in rational entries of
degree at most `B` clears to a polynomial of degree at most `d * B`.
The isolated zeros are preserved on the open locus where the
denominator is nonzero.
-/

namespace SharpLN.ComplexPolynomial

open MvPolynomial Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n B : ℕ} {ι α : Type*}

/-- Common zeros isolated in the ambient complex space. The set
`K` selects which points are counted, without changing isolation. -/
def isolated (K : Set (Input n)) (f : ι → Input n → ℂ) : Set (Input n) :=
  {z | z ∈ K ∧ (∀ i, f i z = 0) ∧ ∀ᶠ w in 𝓝[≠] z, ∃ i, f i w ≠ 0}

def test (p : MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n) (z : Input n) : ℂ :=
  eval (fun i => eval z (R i) / eval z Q) p

def cleared (p : MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n) : Poly n :=
  ∑ t ∈ p.support, C (p.coeff t) * (∏ i ∈ t.support, R i ^ t i) *
    Q ^ (p.totalDegree - ∑ i ∈ t.support, t i)

theorem cleared_eval (p : MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n)
    {z : Input n} (hz : eval z Q ≠ 0) :
    eval z (cleared p R Q) = test p R Q z * (eval z Q) ^ p.totalDegree := by
  classical
  unfold test cleared
  rw [map_sum, eval_eq _ p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hle : (∑ i ∈ t.support, t i) ≤ p.totalDegree := le_totalDegree ht
  simp only [map_mul, eval_C, map_prod, map_pow, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_sub₀ _ hz hle]
  ring

theorem cleared_degree (p : MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n)
    (hR : ∀ i, (R i).totalDegree ≤ B) (hQ : Q.totalDegree ≤ B) :
    (cleared p R Q).totalDegree ≤ p.totalDegree * B := by
  classical
  unfold cleared
  apply totalDegree_finsetSum_le
  intro t ht
  let k := ∑ i ∈ t.support, t i
  have hk : k ≤ p.totalDegree := le_totalDegree ht
  have hpow {A : Poly n} (hA : A.totalDegree ≤ B) (e : ℕ) :
      (A ^ e).totalDegree ≤ e * B :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left e hA)
  have hprod : (∏ i ∈ t.support, R i ^ t i).totalDegree ≤ k * B := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [show k * B = ∑ i ∈ t.support, t i * B from Finset.sum_mul ..]
    exact Finset.sum_le_sum fun i _ => hpow (hR i) (t i)
  have hterm : (C (p.coeff t) * ∏ i ∈ t.support, R i ^ t i).totalDegree ≤ k * B := by
    refine (totalDegree_mul _ _).trans ?_
    simpa only [totalDegree_C, zero_add] using hprod
  calc
    _ ≤ k * B + (p.totalDegree - k) * B :=
      (totalDegree_mul _ _).trans (Nat.add_le_add hterm (hpow hQ _))
    _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hk]

/-- Local equivalence of zero loci suffices even if the tests outside
the open locus are undefined analytically. -/
theorem isolated_congr {K : Set (Input n)} {f g : ι → Input n → ℂ}
    (h : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ∀ i, f i w = 0 ↔ g i w = 0) :
    isolated K f = isolated K g := by
  ext z
  by_cases hz : z ∈ K
  · have hh := h z hz
    have h₀ := hh.self_of_nhds
    have h₁ := hh.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
    constructor
    · rintro ⟨_, he, hi⟩
      refine ⟨hz, fun i => (h₀ i).mp (he i), ?_⟩
      filter_upwards [hi, h₁] with w hw heq
      obtain ⟨i, hi⟩ := hw
      exact ⟨i, mt (heq i).mpr hi⟩
    · rintro ⟨_, he, hi⟩
      refine ⟨hz, fun i => (h₀ i).mpr (he i), ?_⟩
      filter_upwards [hi, h₁] with w hw heq
      obtain ⟨i, hi⟩ := hw
      exact ⟨i, mt (heq i).mp hi⟩
  · simp [isolated, hz]

theorem isolated_cleared (p : ι → MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n)
    (K : Set (Input n)) (hK : ∀ z ∈ K, eval z Q ≠ 0) :
    isolated K (fun i => test (p i) R Q) =
      isolated K (fun i z => eval z (cleared (p i) R Q)) := by
  apply isolated_congr
  intro z hz
  have hc : Continuous (fun w : Input n => eval w Q) := Q.continuous_eval
  filter_upwards [hc.continuousAt.eventually_ne (hK z hz)] with w hw
  intro i
  rw [cleared_eval _ _ _ hw]
  simp [hw]

end

end SharpLN.ComplexPolynomial
