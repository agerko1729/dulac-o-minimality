module

public import SharpLN.ComplexPolynomial
public import SharpLN.AnnularEmbedding

@[expose] public section

/-!
# Polynomial tests on the augmented product of discs and annuli

The common denominator is the product of Euler coordinates only.
Its degree is at most the dimension. Ordinary coordinates may thus
vanish, and punctured factors need no radial cutoff.
-/

namespace SharpLN.ComplexPolynomial

open MvPolynomial Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n d F : ℕ} {ι : Type*}

/-- Product of selected coordinates, equal to one for the empty family. -/
def denominator (s : Finset (Fin n)) : Poly n := ∏ i ∈ s, X i

theorem denom_degree (s : Finset (Fin n)) : (denominator s).totalDegree ≤ n := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.card_le_univ s

@[simp] theorem eval_denom (s : Finset (Fin n)) (z : Input n) :
    eval z (denominator s) = ∏ i ∈ s, z i := by simp [denominator, map_prod]

variable (A : Annular.Product (Fin n))

abbrev Index := Fin n ⊕ ↥A.euler

/-- Coordinates of the augmented embedding in §4.1. -/
def coordinates (z : Input n) : Index A → ℂ :=
  Sum.elim (A.augment z).1 (A.augment z).2

def numerator : Index A → Poly n
  | .inl i => X i * denominator A.euler
  | .inr j => C (A.inner j.val : ℂ) * denominator (A.euler.erase j.val)

theorem num_degree (i : Index A) : (numerator A i).totalDegree ≤ n+1 := by
  cases i with
  | inl i =>
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have := denom_degree A.euler
    omega
  | inr j =>
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (denom_degree _).trans (Nat.le_succ _)

theorem eval_num {z : Input n} (hz : eval z (denominator A.euler) ≠ 0) :
    (fun i => eval z (numerator A i) / eval z (denominator A.euler)) =
      coordinates A z := by
  funext i
  cases i with
  | inl i =>
    change eval z (X i * denominator A.euler) / eval z (denominator A.euler) = z i
    rw [map_mul, eval_X, mul_div_cancel_right₀ _ hz]
  | inr j =>
    change eval z (C (A.inner j.val : ℂ) * denominator (A.euler.erase j.val)) /
      eval z (denominator A.euler) = (A.inner j.val : ℂ) / z j.val
    have hj : z j.val ≠ 0 := Finset.prod_ne_zero_iff.mp ((eval_denom _ z) ▸ hz) _ j.property
    rw [div_eq_div_iff hz hj, map_mul, eval_C, eval_denom, eval_denom, mul_assoc,
      Finset.prod_erase_mul A.euler z j.property]

theorem denom_nonzero (R : ℝ) (z : Input n) (hz : z ∈ A.K R) :
    eval z (denominator A.euler) ≠ 0 := by
  rw [eval_denom]
  exact Finset.prod_ne_zero_iff.mpr (fun i hi => (hz.2 i hi).1)

def annularExponent (F : ℕ) : ℕ := exponent F (F+1)

theorem annularExponent_primrec : Primrec annularExponent :=
  exponent_primrec.comp .id .succ

theorem annularExponent_mono : Monotone annularExponent := by
  intro j k hjk
  exact Nat.mul_le_mul (by omega : j+1+2 ≤ k+1+2) (Nat.add_le_add hjk hjk)

/-- A radius-independent bound for distinct isolated common zeros
of polynomials in the ordinary and reciprocal coordinates. Any format
majorizing the dimension can be used here. -/
theorem annular_bound [Fintype ι] (R : ℝ) (p : ι → MvPolynomial (Index A) ℂ)
    (hd : ∀ i, (p i).totalDegree ≤ d) (hn : n ≤ F) :
    (isolated (A.K R) (fun i z => eval (coordinates A z) (p i))).encard ≤
      (↑((d+2)^annularExponent F) : ℕ∞) := by
  have he : isolated (A.K R) (fun i z => eval (coordinates A z) (p i)) =
      isolated (A.K R) (fun i => test (p i) (numerator A) (denominator A.euler)) := by
    apply isolated_congr
    intro z hz
    have hc := (denominator A.euler).continuous_eval
    filter_upwards [hc.continuousAt.eventually_ne (denom_nonzero A R z hz)] with w hw
    intro i
    rw [test, eval_num A hw]
  rw [he]
  refine (rational_bound p _ _ _ hd (num_degree A)
    ((denom_degree A.euler).trans (Nat.le_succ n)) (denom_nonzero A R)).trans ?_
  exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (annularExponent_mono hn))

end

end SharpLN.ComplexPolynomial
