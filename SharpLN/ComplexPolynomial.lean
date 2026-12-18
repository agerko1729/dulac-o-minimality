module

public import SharpLN.ComplexPolynomialClearing
public import SharpLN.PolyMinima
public import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Isolated complex zeros in the algebraic case of Theorem 4.1

An isolated common zero induces a strict local minimum of the
realified polynomial. The resulting count applies to systems of any
finite length. It counts distinct points and does not estimate local
intersection multiplicities. For rational systems the degrees of the
rational entries are additional input data.
-/

namespace SharpLN.ComplexPolynomial

open MvPolynomial Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n d B : ℕ} {ι α : Type*} [Fintype ι]

/-- The region of interest is arbitrary. Only ambient isolation
matters, so a zero on the boundary is counted as well. -/
theorem count (p : ι → Poly n) (K : Set (Input n)) (hd : ∀ i, (p i).totalDegree ≤ d) :
    (isolated K (fun i z => eval z (p i))).encard ≤ (↑((2*d+2)^(n+n)) : ℕ∞) := by
  obtain ⟨P, hP, he⟩ := sum_normSq p hd
  refine (Set.encard_le_encard_of_injOn ?_ unpack_injective.injOn).trans
    (Minima.polynomial_count (n+n) (2*d) P hP)
  rintro z ⟨_, hzero, hiso⟩
  have hz : eval (unpack z) P = 0 := by simp [he, hzero]
  have hi : ∀ᶠ w in 𝓝 z, w ≠ z → ∃ i, eval w (p i) ≠ 0 :=
    eventually_nhdsWithin_iff.mp hiso
  have hc : Tendsto pack (𝓝 (unpack z)) (𝓝 z) := by
    simpa only [pack_unpack] using continuous_pack.tendsto (unpack z)
  change ∀ᶠ y in 𝓝[≠] (unpack z), eval (unpack z) P < eval y P
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc.eventually hi] with y hy hne
  have hw : pack y ≠ z := by
    intro hw
    exact hne (by simp [← hw])
  obtain ⟨i, hi⟩ := hy hw
  rw [hz, he]
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- A common denominator need only be nonzero at points of the
counting set. Its absolute value need not be bounded from below. -/
theorem rational_count (p : ι → MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n)
    (K : Set (Input n)) (hd : ∀ i, (p i).totalDegree ≤ d)
    (hR : ∀ i, (R i).totalDegree ≤ B) (hQ : Q.totalDegree ≤ B)
    (hK : ∀ z ∈ K, eval z Q ≠ 0) :
    (isolated K (fun i => test (p i) R Q)).encard ≤ (↑((2*(d*B)+2)^(n+n)) : ℕ∞) := by
  rw [isolated_cleared _ _ _ K hK]
  exact count _ K fun i => (cleared_degree (p i) R Q hR hQ).trans
    (Nat.mul_le_mul_right _ (hd i))

/-- An exponent in the test degree, independent of the coefficients,
domain and number of equations. -/
def exponent (n B : ℕ) : ℕ := (B+2)*(n+n)

theorem exponent_primrec : Primrec₂ exponent :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp .snd (.const _)) (Primrec.nat_add.comp .fst .fst)

theorem majorize (n d B : ℕ) : (2*(d*B)+2)^(n+n) ≤ (d+2)^exponent n B := by
  rw [exponent, pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have hB : B+1 ≤ (d+2)^B :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (show 2 ≤ d+2 by omega) B)
  have hd : 2*d+2 ≤ (d+2)^2 := by nlinarith
  exact le_trans (by nlinarith : 2*(d*B)+2 ≤ (B+1)*(2*d+2)) (Nat.mul_le_mul hB hd)

theorem rational_bound (p : ι → MvPolynomial α ℂ) (R : α → Poly n) (Q : Poly n)
    (K : Set (Input n)) (hd : ∀ i, (p i).totalDegree ≤ d)
    (hR : ∀ i, (R i).totalDegree ≤ B) (hQ : Q.totalDegree ≤ B)
    (hK : ∀ z ∈ K, eval z Q ≠ 0) :
    (isolated K (fun i => test (p i) R Q)).encard ≤ (↑((d+2)^exponent n B) : ℕ∞) :=
  (rational_count p R Q K hd hR hQ hK).trans (Nat.cast_le.mpr (majorize n d B))

end

end SharpLN.ComplexPolynomial
