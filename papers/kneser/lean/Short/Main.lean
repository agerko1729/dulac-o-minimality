import Short.Regular
import Short.Language

/-! O-minimality for every normalized analytic Abel coordinate of the full
real exponential with positive derivative everywhere. -/
noncomputable section
namespace Short

theorem oMinimal {A : ℝ → ℝ} (hana : ∀ x, AnalyticAt ℝ A x)
    (hpos : ∀ x, 0 < deriv A x) (hnorm : A 1 = 0)
    (habel : ∀ x, A (Real.exp x) = A x + 1) : OMinimal A := by
  have h : AbelFormalization.IsAbel A :=
    ⟨fun x _ => hana x, fun x _ => hpos x, hnorm, fun x _ => habel x⟩
  exact oMinimal_of_regularZeros (fun x _ => hana x) (strictMono_of_deriv_pos hpos).injective
    habel (regular_zeros h)

end Short
