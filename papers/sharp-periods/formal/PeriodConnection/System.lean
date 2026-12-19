module

public import PeriodConnection.Integrals

@[expose] public section

/-!
# A rational linear differential system for real moments

The differential law is in Fréchet form for arbitrary variations
of the full coefficient list. A polynomial matrix in the
parameters and one reciprocal gives each coordinate derivative.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


variable {m d q : ℕ}

def vector (s : Coeffs m d q) (i : States m d q) := Transport.pmoment s (mon i)

abbrev Table (m d q : ℕ) :=
  Slot m d q → States m d q → States m d q → MvPolynomial (Extended m d q) ℝ

def evaluate (A : Table m d q) (z : Place m d q) (j : Slot m d q) :
    Matrix (States m d q) (States m d q) ℝ :=
  Matrix.of fun i k => MvPolynomial.eval z (A j i k)

/-- A genuine real differential system. The state vector
consists of integrals using the restricted Lebesgue measure. -/
structure System (T : Pivot m d q) (A : Table m d q) : Prop where
  degree : ∀ j i k, (A j i k).totalDegree ≤ limit m d q
  diff : ∀ s ∈ T.regular, Transport.Boundary s → DifferentiableAt ℝ vector s
  ode : ∀ s ∈ T.regular, Transport.Boundary s → ∀ v,
    fderiv ℝ vector s v = ∑ j, flatten v j • (evaluate A (T.lift s) j).mulVec (vector s)

theorem Pivot.has_system (T : Pivot m d q) (hd : 0 < d) (hp : 0 < m+q) : ∃ A, System T A := by
  obtain ⟨B, hB, he⟩ := T.differential_rows hd hp
  choose A hA hAB using hB
  have hh : ∀ s ∈ T.regular, Transport.Boundary s → DifferentiableAt ℝ vector s :=
    fun s hs hb => differentiableAt_pi.mpr (fun i => (T.derivative hs hb (mon i)).1)
  refine ⟨A, fun j i k => (hA j i k).trans (bill_le _ _ _), hh, fun s hs hb v => ?_⟩
  conv_lhs => rw [directions v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  congr 1
  funext i
  unfold vector
  rw [fderiv_pi (fun i => (T.derivative hs hb (mon i)).1)]
  change fderiv ℝ (fun z => Transport.pmoment z (mon i)) s (direction j) =
    ∑ k, MvPolynomial.eval (T.lift s) (A j i k) * Transport.pmoment s (mon k)
  simp only [hAB, (T.derivative hs hb (mon i)).2]
  exact he s hs _ (T.moments_invariant hs hb) j i

end SharpPeriods.Connection
