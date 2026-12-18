import Short.Flat
import AbelFormalization.Stirling
import Mathlib.Analysis.Real.Hyperreal

/-! The evaluations of one unbounded representative, at every logarithmic depth. -/
noncomputable section

namespace Short
open Flat AbelFormalization

abbrev mix {d : ℕ} (u : Fin (d+1) → Hyperreal) (r : Fin (d+1)) : Hyperreal :=
  ∑ j : Fin (d+1),
    (if j ≤ r then (signedStirling (r.val+1) (j.val+1) : Hyperreal) else 0) * u j

structure Stream (d : ℕ) where
  s : ℕ → Hyperreal
  time : Hyperreal
  jet : ℕ → Fin (d+1) → Hyperreal
  large : ∀ k (c : ℝ), Hyperreal.ofReal c ≤ s k
  dec : ∀ k, s (k+1) ≤ s k
  gap : ∀ k, Negl (s (k+1)) (s k)⁻¹
  grows : ∀ c : ℝ, Hyperreal.ofReal c ≤ time
  mtime : ∀ k, Mod (s k) time
  mjet : ∀ k r, Mod (s k) (jet k r)
  first : ∀ k, k ≠ 0 → jet k 0 ≠ 0
  inv : ∀ k, k ≠ 0 → Mod (s k) (jet k 0)⁻¹
  start : ∀ y, s 1 ≤ y → Negl y (s 0)⁻¹ →
    ∀ r, Negl y ((s 0)^(r.val+1) * jet 0 r - mix (jet 1) r)
  next : ∀ k, k ≠ 0 → ∀ r, (s k)^(r.val+1) * jet k r = mix (jet (k+1)) r

end Short
