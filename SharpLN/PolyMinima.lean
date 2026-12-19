module

public import SharpLN.PolyGrid
public import SharpLN.PolyPerturbation
public import SharpLN.StrictMinima

/-!
# A polynomial bound on strict local minima

This elementary deformation proof works in every dimension without
a separate finiteness hypothesis or a regular-value assumption.
-/

public section

set_option autoImplicit false

namespace SharpLN.Minima

open MvPolynomial Set
open scoped Topology

theorem perturbed_count {m N : ℕ} (P : MvPolynomial (Fin m) ℝ)
    (hp : P.totalDegree < N) {t : ℝ} (ht : 0 < t) :
    {x : Fin m → ℝ | IsLocalMin (perturb P N t) x}.encard ≤ (↑(N^m) : ℕ∞) := by
  have hs : {x : Fin m → ℝ | IsLocalMin (perturb P N t) x} ⊆
      {x : Fin m → ℝ | ∀ i, x i ^ N = eval x (residual P N t i)} :=
    fun _ hx i => gradient_system P N ht hx i
  exact (encard_mono hs).trans
    (PolyGrid.count (residual P N t) (fun i => (residual_degree P N t i).trans_lt hp))

/-- All strict local minima, including degenerate ones, fit inside
the same count. The degree bound may be an overestimate. -/
theorem polynomial_count (m D : ℕ) (P : MvPolynomial (Fin m) ℝ) (hp : P.totalDegree ≤ D) :
    {x : Fin m → ℝ | ∀ᶠ y in 𝓝[≠] x, eval x P < eval y P}.encard ≤ (↑((D+2)^m) : ℕ∞) := by
  have h := count (continuous_perturb P (D+2))
    (fun _ ht => perturbed_count P (N := D+2) (by omega) ht)
  simpa only [strict, perturb, zero_mul, add_zero] using h

end SharpLN.Minima
