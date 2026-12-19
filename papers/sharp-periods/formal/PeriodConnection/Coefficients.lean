module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Coefficient space for a labeled polynomial arrangement

Each label has an independent coefficient for every monomial
through degree d. The product topology lets us vary the
coefficients even at arrangements with a zero polynomial.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


abbrev Power (m d : ℕ) := {e : Fin m →₀ ℕ // e.degree ≤ d}

instance powerFintype (m d : ℕ) : Fintype (Power m d) :=
  (Finsupp.finite_of_degree_le (σ := Fin m) d).fintype

abbrev Coeffs (m d q : ℕ) := Fin q → Power m d → ℝ

abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℝ

variable {m d q : ℕ}

def poly (s : Coeffs m d q) (i : Fin q) : Poly m :=
  ∑ e : Power m d, monomial e.1 (s i e)

theorem poly_degree (s : Coeffs m d q) (i : Fin q) : (poly s i).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun e _ => (totalDegree_monomial_le _ _).trans e.2

theorem coeff_poly (s : Coeffs m d q) (i : Fin q) (e : Power m d) :
    (poly s i).coeff e.val = s i e := by
  classical
  rw [poly, coeff_sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [coeff_monomial, ite_eq_right (fun h => hb (Subtype.ext h))]
  · simp

def coefficients (d : ℕ) (p : Fin q → Poly m) : Coeffs m d q :=
  fun i e => (p i).coeff e.1

theorem coeff_outside {p : Poly m} (hp : p.totalDegree ≤ d) {e : Fin m →₀ ℕ}
    (h : ¬ e.degree ≤ d) : p.coeff e = 0 := by
  by_contra he
  exact h ((le_totalDegree (mem_support_iff.mpr he)).trans hp)

theorem poly_rep (p : Fin q → Poly m) (hp : ∀ i, (p i).totalDegree ≤ d) (i : Fin q) :
    poly (coefficients d p) i = p i := by
  ext e
  by_cases he : e.degree ≤ d
  · exact coeff_poly _ _ ⟨e, he⟩
  · rw [coeff_outside (poly_degree _ _) he, coeff_outside (hp i) he]

theorem poly_continuous (i : Fin q) :
    Continuous (fun z : Coeffs m d q × (Fin m → ℝ) => eval z.2 (poly z.1 i)) := by
  simp only [poly, map_sum, eval_monomial, Finsupp.prod]
  fun_prop

end SharpPeriods.Connection
