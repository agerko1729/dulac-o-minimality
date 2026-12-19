module

public import PeriodConnection.Reduce
public import PeriodConnection.Open
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Rational differential law for the bounded moments

Assign one lift to each coefficient direction. Reducing the
Lie derivative gives a matrix on the bounded monomials. The
same matrices work for every invariant functional.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d q : ℕ}

abbrev States (m d q : ℕ) := Power m (cutoff m d q)

namespace Pivot

variable (T : Pivot m d q)

theorem lift_analytic : AnalyticOnNhd ℝ T.lift T.regular := by
  intro s hs
  apply AnalyticAt.pi
  rintro (_ | ⟨i,j⟩)
  · exact (T.discriminant_analytic _ (Set.mem_univ _)).inv hs
  · exact ((ContinuousLinearMap.proj j : (Power m d → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Coeffs m d q →L[ℝ] (Power m d → ℝ))).analyticAt s

theorem composite {a : ℕ} {f : Place m d q → ℝ} (h : Param f a) :
    AnalyticOnNhd ℝ (fun s => f (T.lift s)) T.regular :=
  fun s hs => (h.analytic _ (Set.mem_univ _)).comp (T.lift_analytic s hs)

def driver (u : Rows m q) (z : Place m d q) := T.response z (extract (cutoff m d q) (-u))

theorem driver_shape (u : Rows m q) (a : Axis m q) :
    Shape (fun z => T.driver u z a) (excess m d q) (price m d q) :=
  T.response_shape _ a

theorem driver_solve (s : Coeffs m d q) (hs : s ∈ T.regular)
    (u : Rows m q) (hu : ∀ i, (u i).totalDegree ≤ cutoff m d q) :
    balance (poly s) (T.driver u (T.lift s)) = -u :=
  T.response_solve s hs _ (fun i => by simpa using hu i)

def bill (m d q : ℕ) :=
  price m d q + (excess m d q + cutoff m d q)*fee m d q

theorem differential_rows (hd : 0 < d) (hp : 0 < m+q) :
    ∃ A : Slot m d q → States m d q → States m d q → Place m d q → ℝ,
      (∀ j i k, Param (A j i k) (bill m d q)) ∧
      ∀ s ∈ T.regular, ∀ (μ : Poly m →ₗ[ℝ] ℝ), Invariant (poly s) μ →
        ∀ (j : Slot m d q) (i : States m d q),
          μ (evolve (T.driver (units j) (T.lift s)) (mon i)) =
            ∑ k, A j i k (T.lift s) * μ (mon k) := by
  have h (j : Slot m d q) (i : States m d q) :=
    T.finite_moments hd hp (evolve_shape (T.driver_shape (units j)) (Shape.constant (a := 0) _ (mon_small i)))
  choose A hA he using h
  exact ⟨A, hA, fun s hs μ hμ j i => he j i s hs μ hμ⟩

end Pivot

end SharpPeriods.Connection
