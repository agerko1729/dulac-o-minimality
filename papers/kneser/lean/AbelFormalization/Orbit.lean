-- Adapted from Chernikov, acf1a5a (Apache 2.0), for ordinary exp and Lean 4.35.
import AbelFormalization.Inverse
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Decomposition into a fundamental interval

For a fixed positive `U`, every `x ≥ U` is an iterate of a point in
`[U, E U)`. The number of iterates tends to infinity as `x` tends to infinity.
These are the dynamical facts used in the paper's compact-interval estimates.
-/

noncomputable section

open Set Function Filter

namespace AbelFormalization

/-- The number of integer Abel-time steps above the fundamental interval. -/
def orbitIndex (A : ℝ → ℝ) (U x : ℝ) : ℕ := ⌊A x - A U⌋₊

/-- The point in the fundamental interval obtained by subtracting the whole
number of Abel-time steps. -/
def orbitBase (A : ℝ → ℝ) (U x : ℝ) : ℝ :=
  inverse A (A x - (orbitIndex A U x : ℝ))

namespace IsAbel

variable {A : ℝ → ℝ} (hA : IsAbel A)

include hA

theorem orbitBase_spec {U x : ℝ} (hU : 0 < U) (hx : U ≤ x) :
    orbitBase A U x ∈ Ico U (E U) ∧
    A (orbitBase A U x) = A x - (orbitIndex A U x : ℝ) := by
  have hxpos : 0 < x := hU.trans_le hx
  have hAUx := hA.strictMonoOn.monotoneOn hU hxpos hx
  have hnlow : (orbitIndex A U x : ℝ) ≤ A x - A U :=
    Nat.floor_le (sub_nonneg.mpr hAUx)
  have hnupper : A x - A U < (orbitIndex A U x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlim : A x - (orbitIndex A U x : ℝ) < A (E U) := by
    rw [hA.abel U hU]; linarith
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc (lt_E hU).le
    (hA.continuousOn.mono (fun y hy => hU.trans_le hy.1))
    (show A x - (orbitIndex A U x : ℝ) ∈ Icc (A U) (A (E U)) from ⟨by linarith, hlim.le⟩)
  have heq : orbitBase A U x = v := by
    rw [orbitBase, ← he, hA.inverse_apply (hU.trans_le hv.1)]
  rw [heq]
  exact ⟨⟨hv.1, lt_of_le_of_ne hv.2 (fun hh => by rw [hh] at he; linarith)⟩, he⟩

theorem orbitBase_mem {U x : ℝ} (hU : 0 < U) (hx : U ≤ x) :
    orbitBase A U x ∈ Ico U (E U) :=
  (hA.orbitBase_spec hU hx).1

theorem iterate_orbitBase {U x : ℝ} (hU : 0 < U) (hx : U ≤ x) :
    E^[orbitIndex A U x] (orbitBase A U x) = x := by
  have hs := hA.orbitBase_spec hU hx
  have hp := hU.trans_le hs.1.1
  apply hA.injectiveOn (E_iterate_pos hp _) (hU.trans_le hx)
  rw [hA.abel_iterate hp, hs.2]
  linarith

/-- Every point above `U` is an iterate of a point in the fundamental interval. -/
theorem fundamental_interval_decomposition {U x : ℝ} (hU : 0 < U) (hx : U ≤ x) :
    ∃ (n : ℕ) (u : ℝ), U ≤ u ∧ u < E U ∧ x = E^[n] u := by
  refine ⟨orbitIndex A U x, orbitBase A U x, ?_, ?_, ?_⟩
  · exact (hA.orbitBase_mem hU hx).1
  · exact (hA.orbitBase_mem hU hx).2
  · exact (hA.iterate_orbitBase hU hx).symm

theorem orbitIndex_tendsto_atTop (U : ℝ) :
    Tendsto (orbitIndex A U) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro n
  have he : ∀ᶠ x : ℝ in atTop, (n : ℝ) + A U ≤ A x :=
    hA.tendsto_atTop.eventually (eventually_ge_atTop _)
  exact he.mono fun x hx => Nat.le_floor (by linarith)

end IsAbel
end AbelFormalization
