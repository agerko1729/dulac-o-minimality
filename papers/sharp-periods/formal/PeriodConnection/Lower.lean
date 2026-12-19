module

public import PeriodConnection.Leading
public import PeriodConnection.Higher

@[expose] public section

/-!
# One step of degree reduction

Above the cutoff, cancel the leading Euler field by a lower-degree
lift of its label residual. Their difference is vertical. Integration
by parts then identifies the monomial with a lower-degree polynomial,
uniformly for every functional vanishing on vertical boundaries.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


namespace Pivot

variable {m d q : ℕ} (T : Pivot m d q)

def fee (m d q : ℕ) := 1 + price m d q

/-- Two families agree as moments for every regular parameter and
every boundary-annihilating functional there. -/
def Agrees (p r : Place m d q → Poly m) := ∀ (s : Coeffs m d q), s ∈ T.regular →
  ∀ (μ : Poly m →ₗ[ℝ] ℝ), Invariant (poly s) μ → μ (p (T.lift s)) = μ (r (T.lift s))

theorem lower_one (hd : 0 < d) (hp : 0 < m+q) {n : ℕ} (hn : cutoff m d q ≤ n)
    (e : Power m (n+1)) :
    ∃ r : Place m d q → Poly m, Shape r n (fee m d q) ∧
      T.Agrees (fun _ => monomial e.val 1) r := by
  let p : Poly m := monomial e.val 1
  have he : p.totalDegree ≤ e.val.degree := totalDegree_monomial_le _ _
  by_cases hs : e.val.degree ≤ n
  · exact ⟨fun _ => p, Shape.constant _ (he.trans hs), fun _ _ _ _ => rfl⟩
  let w := weight m d q e.val.degree
  have hw : w ≠ 0 := weight_ne (by omega)
  let u := fun (z : Place m d q) i => p * defect m d (poly (read some z) i)
  have hu (i) : Shape (fun z => u z i) (n+d) 1 := by
    have h := (Shape.constant (a := 0) p (he.trans e.prop)).mul
      (input_shape (some : Slot m d q → Extended m d q) i).residual
    exact h.mono (by omega) le_rfl
  obtain ⟨v, hv, hsol⟩ := T.solve_larger u hp (by have := cutoff_eq (d := d) hp; omega) hu
  refine ⟨fun z => w⁻¹ • boundary (v z), (boundary_shape hv).left _, fun s h μ hμ => ?_⟩
  have hz : balance (poly s) (lead q d p) = balance (poly s) (v (T.lift s)) := by
    change balance _ _ = combine _ _
    rw [hsol s h]
    funext i
    exact lead_balance _ _ _
  have hf := hμ.equal hz
  rw [show boundary (lead q d p) = w • p from lead_boundary e.val 1, map_smul] at hf
  change μ p = μ (w⁻¹ • boundary (v (T.lift s)))
  rw [map_smul, ← hf, smul_smul, inv_mul_cancel₀ hw, one_smul]

end Pivot

end SharpPeriods.Connection
