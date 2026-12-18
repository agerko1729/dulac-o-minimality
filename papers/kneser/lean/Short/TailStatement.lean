import Short.GraphStatement

/-! Tail coordinates for the ordinary exponential. -/
noncomputable section
namespace Short

/-- An Abel equation at positive infinity suffices. The square keeps
every argument inside a closed subray of the analytic domain. -/
def TailTheorem : Prop :=
  ∀ (A : ℝ → ℝ) (a : ℝ), AnalyticOnNhd ℝ A (Set.Ioi a) →
    (∀ x, a < x → 0 < deriv A x) →
    (∀ᶠ x in Filter.atTop, A (Real.exp x) = A x + 1) →
    ∀ b, a < b → GraphOMinimal (fun u v => A (b + u^2) = v)

end Short
