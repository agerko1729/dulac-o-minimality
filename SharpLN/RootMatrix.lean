module

public import SharpLN.RootDependence
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Distinct roots via a Gram determinant

There are two columns per monomial of degree less than `k`.
The columns are shifts of the coefficient lists of the polynomial
and its derivative. Rank loss is a single determinant test, even
when the degree of the polynomial drops.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Matrix
open scoped Matrix ComplexOrder

noncomputable section

variable {R : Type*} [CommRing R] {d k : ℕ}

def columns (p : Polynomial R) (d k : ℕ) : Matrix (Fin (k+d+1)) (Fin k ⊕ Fin k) R :=
  fun i => Sum.elim (fun j => (X ^ j.val * p).coeff i.val)
    (fun j => (X ^ j.val * p.derivative).coeff i.val)

variable {p : Polynomial ℂ}

private theorem coeff_sum (v : Fin k → ℂ) (p : Polynomial ℂ) (i : ℕ) :
    (ofFn k v * p).coeff i = ∑ j, (X ^ j.val * p).coeff i * v j := by
  rw [ofFn_eq_sum_monomial, Finset.sum_mul, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, mul_comm]

theorem columns_apply (p : Polynomial ℂ) (v : Fin k ⊕ Fin k → ℂ) (i : Fin (k+d+1)) :
    (columns p d k *ᵥ v) i =
      (ofFn k (v ∘ Sum.inl) * p + ofFn k (v ∘ Sum.inr) * p.derivative).coeff i.val := by
  simp only [mulVec, dotProduct, columns, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    coeff_add, coeff_sum, Function.comp_apply]

theorem kernel_iff (hk : 1 ≤ k) (hd : p.natDegree ≤ d) (v : Fin k ⊕ Fin k → ℂ) :
    columns p d k *ᵥ v = 0 ↔
      ofFn k (v ∘ Sum.inl) * p + ofFn k (v ∘ Sum.inr) * p.derivative = 0 := by
  let u := ofFn k (v ∘ Sum.inl)
  let q := ofFn k (v ∘ Sum.inr)
  have hu : u.natDegree ≤ k := (ofFn_natDegree_lt hk _).le
  have hq : q.natDegree ≤ k := (ofFn_natDegree_lt hk _).le
  have hr : p.derivative.natDegree ≤ d := (natDegree_derivative_le _).trans (by omega)
  have hb : (u*p + q*p.derivative).natDegree ≤ k+d :=
    (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hu hd))
      (natDegree_mul_le.trans (Nat.add_le_add hq hr)))
  constructor
  · intro h
    ext i
    by_cases hi : i < k+d+1
    · simpa only [columns_apply, Pi.zero_apply, coeff_zero] using congrFun h ⟨i, hi⟩
    · exact coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega))
  · intro h
    ext i
    simp [columns_apply, h]

theorem singular_iff (hp : p ≠ 0) (hk : 1 ≤ k) (hd : p.natDegree ≤ d) :
    ((columns p d k)ᴴ * columns p d k).det = 0 ↔ p.roots.toFinset.card < k := by
  rw [← Matrix.exists_mulVec_eq_zero_iff, root_count_lt hp]
  simp only [Matrix.conjTranspose_mul_self_mulVec_eq_zero, kernel_iff hk hd]
  constructor
  · rintro ⟨v, hv, h⟩
    let u := ofFn k (v ∘ Sum.inl)
    let q := ofFn k (v ∘ Sum.inr)
    change u*p + q*p.derivative = 0 at h
    have hq : q ≠ 0 := by
      intro he
      have he' : u = 0 := by simpa [he, hp] using h
      have ha : v ∘ Sum.inl = 0 := injective_ofFn k (he'.trans (ofFn_zero k).symm)
      have hb : v ∘ Sum.inr = 0 := injective_ofFn k (he.trans (ofFn_zero k).symm)
      apply hv
      funext j
      cases j with
      | inl i => exact congrFun ha i
      | inr i => exact congrFun hb i
    refine ⟨q, hq, ofFn_natDegree_lt hk _, -u, ?_⟩
    rw [mul_neg, mul_comm p]
    exact eq_neg_of_add_eq_zero_right h
  · rintro ⟨q, hq, hdeg, u, hu⟩
    have hb : (-u).natDegree < k := by
      rw [natDegree_neg]
      by_cases he : u = 0
      · simpa [he] using (show 0 < k from hk)
      have hh := natDegree_mul_le (p := q) (q := p.derivative)
      rw [hu, natDegree_mul hp he] at hh
      have hder := natDegree_derivative_le p
      omega
    let v := Sum.elim (toFn k (-u)) (toFn k q)
    have ha : ofFn k (v ∘ Sum.inl) = -u := ofFn_comp_toFn_eq_id_of_natDegree_lt hb
    have hc : ofFn k (v ∘ Sum.inr) = q := ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
    refine ⟨v, ?_, ?_⟩
    · intro h
      apply hq
      simpa [h] using hc.symm
    · rw [ha, hc, hu, neg_mul, mul_comm p, neg_add_cancel]

end
end SharpLN.Delineation
