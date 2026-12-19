module

public import PeriodConnection.Directions
public import PeriodTransport.Moments

@[expose] public section

/-!
# Applying the polynomial inverse to the real moment integral

On the regular set the common inverse constructs unit lifts
with continuous polynomial coefficients. Thus both integration
by parts and parameter differentiation apply to the actual
singular densities without an integrability hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d q : ℕ}

theorem equations {P u : Rows m q} {v : Factors m q} (h : balance P v = -u) :
    Transport.Equations P u (field v) (rate v) := by
  intro i
  have he := congrFun h i
  rw [balance_eq, action_eq, Pi.neg_apply] at he
  rw [rate, neg_mul]
  linear_combination he

theorem evolve_eq (v : Factors m q) (f : Poly m) :
    evolve v f = Transport.operator (field v) (rate v) f := by
  simp only [evolve, action_eq, boundary_eq, Transport.operator, Transport.drift]

namespace Pivot

variable (T : Pivot m d q)

theorem continuousPoly {p : Place m d q → Poly m} {n b : ℕ} (h : Shape p n b) :
    Transport.ContinuousPoly T.regular (fun s => p (T.lift s)) :=
  ⟨n, fun s _ => h.degree (T.lift s), fun a => (T.composite (h.coeff a.val)).continuousOn⟩

theorem unit_fields : Transport.PolyUnits T.regular := by
  intro j
  let u := Transport.oneLabel m j
  have hu (i) : (u i).totalDegree ≤ cutoff m d q := by
    by_cases h : i = j <;> simp [u, Transport.oneLabel, h]
  let w := T.driver u
  refine ⟨fun s => field (w (T.lift s)), fun s => rate (w (T.lift s)), ?_, ?_, ?_⟩
  · exact fun k => T.continuousPoly (field_shape (T.driver_shape u) k)
  · exact fun i => T.continuousPoly (T.driver_shape u (.inr i)).neg
  · intro s hs
    exact equations (T.driver_solve s hs u hu)

theorem moments_invariant {s : Coeffs m d q} (hs : s ∈ T.regular) (hb : Transport.Boundary s) :
    Invariant (poly s) (Transport.functional T.unit_fields hs hb) := by
  intro v hv
  change Transport.pmoment s (boundary v) = 0
  have he : balance (poly s) v = -(0 : Rows m q) := by simpa using hv
  rw [boundary_eq]
  exact Transport.pmoment_vertical T.unit_fields hs hb (equations he)

theorem derivative {s : Coeffs m d q} (hs : s ∈ T.regular) (hb : Transport.Boundary s)
    (u : Poly m) :
    DifferentiableAt ℝ (fun z => Transport.pmoment z u) s ∧ ∀ j : Slot m d q,
      fderiv ℝ (fun z => Transport.pmoment z u) s (direction j) =
        Transport.pmoment s (evolve (T.driver (units j) (T.lift s)) u) := by
  obtain ⟨hd, he⟩ := Transport.pmoment_derivative T.open_regular T.unit_fields hs hb u
  refine ⟨hd, fun j => ?_⟩
  have hk : d ≤ cutoff m d q := Nat.le_mul_of_pos_left d (by have := j.1.isLt; omega)
  have hh := equations (T.driver_solve s hs (units j) (fun i => (units_degree j i).trans hk))
  rw [evolve_eq]
  apply he
  rwa [direction_poly]

end Pivot

end SharpPeriods.Connection
