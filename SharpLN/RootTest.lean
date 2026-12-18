module

public import SharpLN.RootMatrix
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A polynomial rank test in the base variables

The specialized polynomial has real coefficients. The Gram
determinant can be formed over the real polynomial ring before
specializing. Each determinant costs linear degree in the
number of columns and linear degree in the input coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Matrix Polynomial
open scoped Matrix

noncomputable section

variable {σ : Type*} {d k L : ℕ}

abbrev Base (σ : Type*) := MvPolynomial σ ℝ
abbrev Family (σ : Type*) := Polynomial (Base σ)

def point (x : σ → ℝ) : Base σ →+* ℂ := Complex.ofRealHom.comp (MvPolynomial.eval x)

def test (p : Family σ) (d k : ℕ) : Base σ :=
  ((columns p d k)ᵀ * columns p d k).det

theorem columns_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : Polynomial R) :
    (columns p d k).map f = columns (p.map f) d k := by
  ext i j
  cases j <;> simp [columns, ← coeff_map, derivative_map]

theorem test_eval (p : Family σ) (x : σ → ℝ) :
    point x (test p d k) =
      ((columns (p.map (point x)) d k)ᴴ * columns (p.map (point x)) d k).det := by
  let f := point x
  let M := columns p d k
  have ht : (Mᵀ).map f = (M.map f)ᴴ := by
    ext i j
    simp [f, point]
  change f (Mᵀ * M).det = _
  rw [RingHom.map_det]
  change (((Mᵀ * M).map f)).det = _
  rw [Matrix.map_mul, ht, show M.map f = _ from columns_map f p]

theorem test_zero (p : Family σ) (x : σ → ℝ) (hd : p.natDegree ≤ d) (hk : 1 ≤ k)
    (hp : p.map (point x) ≠ 0) :
    MvPolynomial.eval x (test p d k) = 0 ↔ (p.map (point x)).roots.toFinset.card < k := by
  rw [← singular_iff hp hk (natDegree_map_le.trans hd), ← test_eval]
  simp [point]

theorem columns_degree (p : Family σ) (h : ∀ j, (p.coeff j).totalDegree ≤ L) (i j) :
    ((columns p d k) i j).totalDegree ≤ L := by
  have hder (a : ℕ) : (p.derivative.coeff a).totalDegree ≤ L := by
    rw [coeff_derivative]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hh : ((a : Base σ) + 1) = MvPolynomial.C (a+1 : ℝ) := by simp
    simp only [hh, MvPolynomial.totalDegree_C, add_zero]
    exact h _
  cases j with
  | inl j =>
    dsimp only [columns, Sum.elim_inl]
    rw [coeff_X_pow_mul']
    split
    · exact h _
    · simp
  | inr j =>
    dsimp only [columns, Sum.elim_inr]
    rw [coeff_X_pow_mul']
    split
    · exact hder _
    · simp

theorem det_degree {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Base σ))
    (h : ∀ i j, (M i j).totalDegree ≤ L) : M.det.totalDegree ≤ Fintype.card ι * L := by
  rw [det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro τ _
  have hh : (∏ i, M (τ i) i).totalDegree ≤ Fintype.card ι * L := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (τ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with he | he <;> simpa [he] using hh

theorem test_degree (p : Family σ) (h : ∀ j, (p.coeff j).totalDegree ≤ L) :
    (test p d k).totalDegree ≤ 4*k*L := by
  let M := columns p d k
  have hb (i j) : ((Mᵀ * M) i j).totalDegree ≤ L+L := by
    rw [Matrix.mul_apply]
    apply MvPolynomial.totalDegree_finsetSum_le
    exact fun r _ => (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (columns_degree p h r i) (columns_degree p h r j))
  refine (det_degree _ hb).trans_eq ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

end
end SharpLN.Delineation
