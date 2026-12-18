-- Adapted from Chernikov, acf1a5a (Apache 2.0), for ordinary exp and Lean 4.35.
import AbelFormalization.ComplexLog
import AbelFormalization.ExpLogDomain

/-!
# Iterated logarithms on disks along a real orbit

The radius of a sufficiently small disk does not increase at any logarithmic
step. The statements hold for every iterate count, as required when that count
depends on the real center tending to infinity.
-/

noncomputable section

namespace AbelFormalization

open Set Function

theorem posPreimage_of_lower {n : ℕ} {x : ℝ} (h : E^[n] 0 < x) :
    PositivePreimage n x := by
  induction n generalizing x with
  | zero => exact ⟨x,h,rfl⟩
  | succ n ih =>
      rw [iterate_succ_apply'] at h
      have hx : 0 < x := (Real.exp_pos _).trans h
      obtain ⟨u,hu,he⟩ := ih ((Real.lt_log_iff_exp_lt hx).mpr h)
      refine ⟨u,hu,?_⟩
      rw [iterate_succ_apply',he]
      exact Real.exp_log hx

theorem complexL_iterate_ofReal {x : ℝ} {n : ℕ} (hx : PositivePreimage n x) :
    complexL^[n] (x : ℂ) = (L^[n] x : ℂ) := by
  obtain ⟨u,_,rfl⟩ := hx
  rw [L_iterate_E_iterate]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply (f := complexL), iterate_succ_apply' (f := E),
        complexL_ofReal (show 0 ≤ E _ from (Real.exp_pos _).le), L_E, ih]

theorem complexL_E (x : ℝ) : complexL (E x : ℂ) = (x : ℂ) := by
  rw [complexL_ofReal (by simp [E]; positivity), L_E]

theorem complexL_mapsTo_ball_of_radius_le {c r : ℝ}
    (hr : 0 < r) (hc : r + 1 ≤ c) :
    MapsTo complexL (Metric.ball (c : ℂ) r) (Metric.ball (L c : ℂ) r) := by
  have hd : r < c := by linarith
  have hm := complexL_mapsTo_ball hr hd
  rw [complexL_ofReal (by linarith)] at hm
  apply hm.mono_right
  apply Metric.ball_subset_ball
  apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
  nlinarith

/-- The full return to the fundamental disk is analytic and stays in that
disk, regardless of the number of iterates. -/
theorem complexL_iterate_disk {u ρ : ℝ} (hρ : 0 < ρ) (hu : ρ ≤ u) (n : ℕ) :
    AnalyticOnNhd ℂ (complexL^[n]) (Metric.ball (E^[n] u : ℂ) ρ) ∧
      MapsTo (complexL^[n]) (Metric.ball (E^[n] u : ℂ) ρ) (Metric.ball (u : ℂ) ρ) := by
  have hup : 0 < u := hρ.trans_le hu
  induction n with
  | zero =>
      constructor
      · exact analyticOnNhd_id
      · exact mapsTo_id _
  | succ n ih =>
      have hnc : ρ ≤ E^[n] u := hu.trans
        (by simpa using (E_iterate_strictMono hup).monotone (Nat.zero_le n))
      have hec : ρ + 1 ≤ E (E^[n] u) := by
        exact (add_le_add_left hnc 1).trans (Real.add_one_le_exp _)
      have hm := complexL_mapsTo_ball_of_radius_le hρ hec
      rw [L_E] at hm
      have ha := complexL_analyticOnNhd_ball (by linarith : ρ < E (E^[n] u))
      constructor
      · simpa only [iterate_succ, iterate_succ_apply'] using ih.1.comp ha hm
      · simpa only [iterate_succ, iterate_succ_apply'] using ih.2.comp hm

/-- The first logarithm can start from a disk of any fixed radius, provided
its image radius is at most the small radius used for the remaining steps. -/
theorem complexL_iterate_large_disk {u ρ M : ℝ}
    (hρ : 0 < ρ) (hu : ρ ≤ u) (hM : 0 < M) (n : ℕ)
    (hx : M < E^[n + 1] u)
    (hsmall : M / (E^[n + 1] u - M) ≤ ρ) :
    AnalyticOnNhd ℂ (complexL^[n + 1]) (Metric.ball (E^[n + 1] u : ℂ) M) ∧
      MapsTo (complexL^[n + 1]) (Metric.ball (E^[n + 1] u : ℂ) M)
        (Metric.ball (u : ℂ) ρ) := by
  have hm := complexL_mapsTo_ball hM hx
  rw [iterate_succ_apply', complexL_E] at hm
  have hm' : MapsTo complexL (Metric.ball (E^[n + 1] u : ℂ) M)
      (Metric.ball (E^[n] u : ℂ) ρ) := by
    rw [iterate_succ_apply'] at hsmall ⊢
    apply hm.mono_right
    exact Metric.ball_subset_ball hsmall
  have ha := complexL_analyticOnNhd_ball hx
  have hi := complexL_iterate_disk hρ hu n
  constructor
  · simpa only [iterate_succ] using hi.1.comp ha hm'
  · simpa only [iterate_succ] using hi.2.comp hm'

end AbelFormalization
