module

public import PeriodConnection.Parameter
public import PeriodConnection.Euler

@[expose] public section

/-!
# Separate degrees for parameters and fiber variables

Families of polynomials have one bound on the fiber degree
and another on the parameter degree of all coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {σ ι : Type} {m d e a b : ℕ}

structure Shape (p : Input σ → Poly m) (d a : ℕ) : Prop where
  degree : ∀ x, (p x).totalDegree ≤ d
  coeff : ∀ j, Param (fun x => (p x).coeff j) a

namespace Shape

variable {p q : Input σ → Poly m}

theorem constant (v : Poly m) (h : v.totalDegree ≤ d) : Shape (fun _ : Input σ => v) d a :=
  ⟨fun _ => h, fun _ => Param.constant _⟩

theorem mono (h : Shape p d a) (hd : d ≤ e) (ha : a ≤ b) : Shape p e b :=
  ⟨fun x => (h.degree x).trans hd, fun j => (h.coeff j).mono ha⟩

theorem add (hp : Shape p d a) (hq : Shape q d a) : Shape (fun x => p x + q x) d a := by
  refine ⟨fun x => (totalDegree_add _ _).trans (max_le (hp.degree x) (hq.degree x)), fun j => ?_⟩
  simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using (hp.coeff j).add (hq.coeff j)

theorem scale {r : Input σ → ℝ} (hr : Param r b) (hp : Shape p d a) :
    Shape (fun x => r x • p x) d (b+a) := by
  refine ⟨fun z => (totalDegree_smul_le _ _).trans (hp.degree z), fun j => ?_⟩
  simpa only [smul_eq_C_mul, coeff_C_mul] using hr.mul (hp.coeff j)

theorem left (hp : Shape p d a) (c : ℝ) : Shape (fun z => c • p z) d a := by
  simpa only [zero_add] using scale (Param.constant (a := 0) c) hp

theorem neg (hp : Shape p d a) : Shape (fun x => -p x) d a := by
  simpa only [neg_one_smul] using hp.left (-1)

theorem sub (hp : Shape p d a) (hq : Shape q d a) : Shape (fun x => p x - q x) d a := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem sum (s : Finset ι) {u : ι → Input σ → Poly m} (h : ∀ i ∈ s, Shape (u i) d a) :
    Shape (fun x => ∑ i ∈ s, u i x) d a := by
  refine ⟨fun x => totalDegree_finsetSum_le (fun i hi => (h i hi).degree x), fun j => ?_⟩
  simp only [coeff_sum]
  exact Param.sum s fun i hi => (h i hi).coeff j

theorem mul (hp : Shape p d a) (hq : Shape q e b) : Shape (fun x => p x * q x) (d+e) (a+b) := by
  refine ⟨fun z => (totalDegree_mul _ _).trans (Nat.add_le_add (hp.degree z) (hq.degree z)),
    fun j => ?_⟩
  simp only [coeff_mul]
  exact Param.sum _ (fun i _ => (hp.coeff i.1).mul (hq.coeff i.2))

theorem of_coefficients (f : Input σ → Coeffs m d 1) (h : ∀ i, Param (fun z => f z 0 i) a) :
    Shape (fun z => poly (f z) 0) d a := by
  refine ⟨fun z => poly_degree _ _, fun j => ?_⟩
  by_cases hj : j.degree ≤ d
  · have he (z : Input σ) : (poly (f z) 0).coeff j = f z 0 ⟨j, hj⟩ := coeff_poly _ _ ⟨_, hj⟩
    simpa only [he] using h ⟨j,hj⟩
  · have he (z : Input σ) : (poly (f z) 0).coeff j = 0 := coeff_outside (poly_degree _ _) hj
    simpa only [he] using Param.constant (σ := σ) (a := a) 0

theorem linear (hp : Shape p d a) (T : Poly m →ₗ[ℝ] Poly m)
    (hd : ∀ t : Poly m, t.totalDegree ≤ d → (T t).totalDegree ≤ e) :
    Shape (fun z => T (p z)) e a := by
  have he (z : Input σ) :
      T (p z) = ∑ i : Power m d, (p z).coeff i.1 • T (monomial i.1 1) := by
    conv_lhs => rw [← poly_rep (fun _ : Fin 1 => p z) (fun _ => hp.degree z) 0, poly, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rfl
  simp only [he]
  apply Shape.sum
  intro i _
  have hh := hd (monomial i.val 1) ((totalDegree_monomial_le _ _).trans i.2)
  exact scale (hp.coeff _) (Shape.constant (a := 0) _ hh)

theorem euler (hp : Shape p d a) (j : Fin m) : Shape (fun z => delta j (p z)) d a :=
  hp.linear _ (fun g h => (delta_degree j g).trans h)

theorem residual (hp : Shape p d a) : Shape (fun z => defect m d (p z)) (d-1) a :=
  hp.linear _ (defect_degree d)

end Shape

end SharpPeriods.Connection
