module

public import SharpLN.SmoothMatrixTests

@[expose] public section

/-!
# Uniform budgets for angle and separation tests

Both linear maps may include additional projections
determined by earlier choices of directions. All such
fixed linear combinations use the same exponent.
-/

namespace SharpLN.SmoothSA

open Set Function Ordinary FiberDescent

noncomputable section

set_option autoImplicit false

variable {m q r s D d : ℕ} (F : E q →L[ℝ] E r) (G : E q →L[ℝ] E s) {c : ℝ}

theorem angle_cost (hc : 0 ≤ c) :
    SignBudget id {u : Vars m q → ℝ | c * ‖F (matrixVar u (point (directionVar u)))‖ ≤
      ‖G (matrixVar u (point (directionVar u)))‖} 5 := by
  have h := ((matrixExpr (m := m)).project F).normSq.scale (c^2)
  have hh := h.le (matrixExpr.project G).normSq
  simpa only [← mul_pow,sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)] using hh

variable {a : ℕ → ℕ} (h : Eliminate (sharp a)) {B : E m → E m →L[ℝ] E q} {K : Set (E m)}
  (hg : SignBudget matrixCoords {u | u.1 ∈ K ∧ u.2 = B u.1} d) (hd : d ≤ D)
  (P : Patch m D) (hr : P.r ≤ m) (hs : P.source ⊆ point ⁻¹' K)

include h hg hd hr hs

theorem Eliminate.angle_test (hc : 0 ≤ c) :
    SignBudget id {x | x ∈ P.source ∧ ∀ v ∈ P.plane x,
      c * ‖F (B (point x) (point v))‖ ≤ ‖G (B (point x) (point v))‖} ((D+2)^matrixPower a m q) :=
  h.tangent_cost hg hd P hr hs (R := fun A v => c * ‖F (A (point v))‖ ≤ ‖G (A (point v))‖)
    (angle_cost F G hc) (by omega)

theorem Eliminate.clearance_test (w : E r) (hc : 0 ≤ c) :
    SignBudget id {x | x ∈ P.source ∧ ∀ v ∈ P.plane x,
      c ≤ ‖w - F (B (point x) (point v))‖} ((D+2)^matrixPower a m q) :=
  h.tangent_cost hg hd P hr hs (R := fun A v => c ≤ ‖w - F (A (point v))‖)
    (clearance_cost F w hc) (by omega)

theorem Eliminate.injection_test :
    SignBudget id {x | x ∈ P.source ∧ ∀ v ∈ P.plane x,
      B (point x) (point v) = 0 → v = 0} ((D+2)^matrixPower a m q) :=
  h.tangent_cost hg hd P hr hs (R := fun A v => A (point v) = 0 → v = 0) nondegenerate_cost le_rfl

end
end SharpLN.SmoothSA
