-- Adapted from Chernikov, acf1a5a (Apache 2.0), for ordinary exp and Lean 4.35.
import AbelFormalization.Basic
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace AbelFormalization
open Set Function Filter

def L (x : ℝ) : ℝ := Real.log x
theorem E_L {x : ℝ} (hx : 0 < x) : E (L x) = x := Real.exp_log hx
theorem L_E (x : ℝ) : L (E x) = x := Real.log_exp x

theorem L_iterate_E_iterate (x : ℝ) (d : ℕ) : L^[d] (E^[d] x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [iterate_succ_apply (f := L), iterate_succ_apply' (f := E), L_E, ih]

def inverse (A : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn A (Set.Ioi 0)

theorem IsAbel.inverse_apply {A : ℝ → ℝ} (hA : IsAbel A) {x : ℝ} (hx : 0 < x) :
    inverse A (A x) = x := hA.injectiveOn.leftInvOn_invFunOn hx

end AbelFormalization
