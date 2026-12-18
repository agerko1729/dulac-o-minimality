import AbelFormalization.Inverse

/-! Exact finite logarithmic iterates for the ordinary exponential.
An arbitrary positive input need not have positive iterated logarithms. -/

noncomputable section
namespace AbelFormalization
open Set Filter Function

def PositivePreimage (d : ℕ) (x : ℝ) : Prop := ∃ u, 0 < u ∧ E^[d] u = x

theorem L_iterate_pos {d : ℕ} {x : ℝ} (hx : PositivePreimage d x) :
    0 < L^[d] x := by
  rcases hx with ⟨u, hu, rfl⟩
  rwa [L_iterate_E_iterate]

theorem E_iterate_L_iterate {d : ℕ} {x : ℝ} (hx : PositivePreimage d x) :
    E^[d] (L^[d] x) = x := by
  rcases hx with ⟨u, _, rfl⟩
  rw [L_iterate_E_iterate]

theorem tendsto_L_atTop : Tendsto L atTop atTop := Real.tendsto_log_atTop

theorem tendsto_L_iterate_atTop (d : ℕ) :
    Tendsto (L^[d]) atTop atTop := tendsto_L_atTop.iterate d

theorem eventually_positivePreimage (d : ℕ) : ∀ᶠ x in atTop, PositivePreimage d x := by
  induction d with
  | zero =>
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact ⟨x, hx, rfl⟩
  | succ d ih =>
      filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_L_atTop.eventually ih] with x hx h
      obtain ⟨u, hu, he⟩ := h
      exact ⟨u, hu, by rw [iterate_succ_apply', he, E_L hx]⟩

theorem IsAbel.time_at_depth {A : ℝ → ℝ} (hA : IsAbel A) {d : ℕ} {x : ℝ}
    (hx : PositivePreimage d x) :
    A x = A (L^[d] x) + d := by
  rcases hx with ⟨u, hu, rfl⟩
  rw [L_iterate_E_iterate, hA.abel_iterate hu d]

end AbelFormalization
