module

public import PeriodConverse.Equivalent

@[expose] public section

/-!
# The smooth Fermat specialization
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The finite homogeneous monomial basis
-/

section Basis

open MvPolynomial
open scoped Classical

abbrev P (n : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Fin n) R

abbrev Degree (n d : ℕ) := {α : Fin n →₀ ℕ // Finsupp.degree α = d}

noncomputable instance (n d : ℕ) : Fintype (Degree n d) := (Finsupp.finite_of_degree_eq d).fintype

variable {n d : ℕ} {R : Type*} [CommSemiring R]

theorem expand {p : P n R} (h : p.IsHomogeneous d) :
    p = ∑ a : Degree n d, monomial a.val (p.coeff a.val) := by
  ext a
  rw [coeff_sum]
  by_cases ha : Finsupp.degree a = d
  · rw [Finset.sum_eq_single (⟨a,ha⟩ : Degree n d)]
    · simp
    · intro b _ hb
      have he : b.val ≠ a := fun e => hb (Subtype.ext e)
      simp [coeff_monomial,he]
    · simp
  · rw [h.coeff_eq_zero ha]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have he : b.val ≠ a := fun e => ha (e ▸ b.property)
    simp [coeff_monomial,he]

abbrev high (n d : ℕ) := (n+1)*d

namespace Degree

variable (a : Degree (n+1) (high n d))

theorem large : ∃ i, d ≤ a.val i := by
  by_contra! h
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have he := a.property
  rw [Finsupp.degree_eq_sum] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,he,high,lt_self_iff_false] at ht

def pivot := a.large.choose

def tail := a.val - Finsupp.single a.pivot d

theorem recover : tail a + Finsupp.single a.pivot d = a.val :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr a.large.choose_spec)

theorem weight : Finsupp.degree (tail a) + d = high n d := by
  have h := congrArg Finsupp.degree a.recover
  simpa only [map_add,Finsupp.degree_single,a.property] using h

end Degree

end Basis

/-!
## Scaling and differentiation of homogeneous forms
-/

section Euler

open MvPolynomial
open scoped Classical

variable {n d : ℕ} {R : Type*} [CommSemiring R] {p : P n R}

theorem scaling (h : p.IsHomogeneous d) (x : Fin n → R) (c : R) :
    eval (c • x) p = c^d * eval x p := by
  rw [expand h,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he (y : Fin n → R) : eval y (monomial a.val (p.coeff a.val)) = p.coeff a.val * ∏ i, y i ^ a.val i := by
    rw [eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rw [he,he]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum,a.property]
  ac_rfl

theorem derivative (h : p.IsHomogeneous d) (i : Fin n) : (pderiv i p).IsHomogeneous (d-1) := by
  intro a ha
  change (Finsupp.weight (fun _ : Fin n => (1 : ℕ))) a = d-1
  rw [← Finsupp.degree_eq_weight_one]
  have hh : p.coeff (a+Finsupp.single i 1) ≠ 0 := by
    intro he
    rw [coeff_pderiv,he,zero_mul] at ha
    exact ha rfl
  have he : Finsupp.degree (a+Finsupp.single i 1) = d := by_contra fun hn => hh (h.coeff_eq_zero hn)
  rw [map_add,Finsupp.degree_single] at he
  omega

theorem euler (h : p.IsHomogeneous d) : ∑ i, X i * pderiv i p = d • p := by
  rw [expand h]
  simp only [map_sum,Finset.mul_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [X_mul_pderiv_monomial,← Finset.sum_smul,← Finsupp.degree_eq_sum,a.property]

theorem eval_euler (h : p.IsHomogeneous d) (x : Fin n → R) :
    ∑ i, x i * eval x (pderiv i p) = (d : R) * eval x p := by
  simpa only [map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] using congrArg (eval x) (euler h)

end Euler

/-!
## A determinant detecting smooth cyclic covers
-/

section Rows

open MvPolynomial
open scoped Classical

variable {n d : ℕ} {R T : Type*} [CommRing R] [CommRing T]

abbrev Index (n d : ℕ) := Degree (n+1) (high n d)

/-- The diagonal specialization at the Fermat polynomial eliminates the
need for a generic smoothness or a resultant hypothesis. -/
def row (p : P (n+1) R) (a : Index n d) :=
  monomial a.tail 1 * (X a.pivot * pderiv a.pivot p)

def table (d : ℕ) (p : P (n+1) R) : Matrix (Index n d) (Index n d) R :=
  fun a b => (row p a).coeff b.val

def disc (d : ℕ) (p : P (n+1) R) := (table d p).det

theorem row_weight {p : P (n+1) R} (h : p.IsHomogeneous d) (hd : 0 < d) (a : Index n d) :
    (row p a).IsHomogeneous (high n d) := by
  have he := (isHomogeneous_X R a.pivot).mul (derivative h a.pivot)
  rw [show 1+(d-1) = d by omega] at he
  have ht := (isHomogeneous_monomial (1 : R) (d := a.tail) rfl).mul he
  rwa [a.weight] at ht

theorem disc_map (f : R →+* T) (p : P (n+1) R) : disc d (map f p) = f (disc d p) := by
  unfold disc
  rw [RingHom.map_det]
  congr 1
  ext a b
  change (row (map f p) a).coeff b.val = f ((row p a).coeff b.val)
  rw [← coeff_map]
  simp only [row,pderiv_map,map_mul,map_monomial,map_one,map_X]

theorem nonsingular [NoZeroDivisors R] {p : P (n+1) R} (h : p.IsHomogeneous d) (hd : 0 < d)
    (hp : disc d p ≠ 0) {x : Fin (n+1) → R} (hx : x ≠ 0) : ∃ i, x i * eval x (pderiv i p) ≠ 0 := by
  by_contra! hz
  let v (a : Index n d) := eval x (monomial a.val 1)
  have he : (table d p).mulVec v = 0 := by
    funext a
    have ha : eval x (row p a) = 0 := by simp only [row,map_mul,eval_X,hz,mul_zero]
    rw [expand (row_weight h hd a),map_sum] at ha
    simpa only [Matrix.mulVec,dotProduct,table,v,Pi.zero_apply,eval_monomial,one_mul] using ha
  have hh := Matrix.eq_zero_of_mulVec_eq_zero hp he
  apply hx
  funext i
  let a : Index n d := ⟨Finsupp.single i (high n d),Finsupp.degree_single ..⟩
  have hv : x i ^ high n d = 0 := by
    have h' := congrFun hh a
    simpa only [v,a,Pi.zero_apply,← X_pow_eq_monomial,map_pow,eval_X] using h'
  exact by_contra fun h' => pow_ne_zero _ h' hv

end Rows

/-!
## The smooth Fermat specialization
-/

section Fermat

open MvPolynomial
open scoped Classical

variable {n d : ℕ} {R T : Type*} [CommRing R] [CommRing T]

def fermat (n d : ℕ) (R : Type*) [CommRing R] : P (n+1) R := ∑ i, X i^d

theorem fermat_hom : (fermat n d R).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i d

theorem fermat_map (f : R →+* T) : map f (fermat n d R) = fermat n d T := by
  simp only [fermat,map_sum,map_pow,map_X]

theorem fermat_eval (x : Fin (n+1) → R) : eval x (fermat n d R) = ∑ i, x i^d := by
  simp only [fermat,map_sum,map_pow,eval_X]

theorem fermat_euler (i : Fin (n+1)) :
    X i * pderiv i (fermat n d R) = monomial (Finsupp.single i d) (d : R) := by
  simp only [fermat,X_pow_eq_monomial,map_sum,Finset.mul_sum,X_mul_pderiv_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finsupp.single_eq_same,smul_monomial,nsmul_eq_mul,mul_one]
  · intro j _ h; simp [h]
  · simp

theorem fermat_row (a : Index n d) : row (fermat n d R) a = monomial a.val (d : R) := by
  rw [row,fermat_euler,monomial_mul_monomial,one_mul,a.recover]

theorem fermat_table : table d (fermat n d R) = Matrix.diagonal (fun _ : Index n d => (d : R)) := by
  ext a b
  by_cases h : a = b
  · subst b; simp [table,fermat_row]
  · have he : a.val ≠ b.val := fun e => h (Subtype.ext e)
    simp [table,fermat_row,coeff_monomial,he,h]

theorem fermat_disc : disc d (fermat n d R) = (d : R)^Fintype.card (Index n d) := by
  simp only [disc,fermat_table,Matrix.det_diagonal,Finset.prod_const,Finset.card_univ]

end Fermat

end
end SharpPeriods.Cyclic
