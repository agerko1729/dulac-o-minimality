module

public import PeriodRoots.Action
public import PeriodRoots.Labels

@[expose] public section

/-!
# The root differential equations for actual singular integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial SharpPeriods.Horizontal

variable {r d q : ℕ}

def state (s : Connection.Coeffs 1 d q) (z : Space r) (i : Fin r) := mu s (basis z i)

theorem rate_output (s : Connection.Coeffs 1 d q) (L : Fin r → Fin q)
    (z v : Space r) (c w : Space q) (i : Fin r) (hz : Function.Injective z) :
    mu s ((∑ j, spread z v i j) - C (v i) * pderiv 0 (basis z i) +
      remainder (C (v i) * basis z i) (rate L z v c w i)) =
      (1/2 : ℂ) * (∑ j, term z v (state s z) i j) +
        ((∑ a, w a / c a) * (-1/2)) * state s z i := by
  have hu : pderiv 0 (C (v i) * basis z i) = C (v i) * pderiv 0 (basis z i) := by
    rw [Derivation.leibniz,pderiv_C,smul_eq_mul,smul_zero,add_zero]
  unfold remainder
  rw [hu,rate_sum]
  have hb (j) : mu s (spread z v i j) = term z v (state s z) i j := by
    rw [spread_eq z v i j hz,map_smul,map_sub,smul_eq_mul]
    rfl
  simp only [map_add,map_sub,← smul_eq_C_mul,map_smul,smul_eq_mul,map_sum (mu s),hb]
  unfold state
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E}
  {Z : E → Space r} {G : E → Space q} {F : E → Connection.Coeffs 1 d q}
  {L : Fin r → Fin q}

theorem state_derivative (hF : DifferentiableAt ℝ F x) (hZ : DifferentiableAt ℝ Z x)
    (hG : DifferentiableAt ℝ G x) (he : ∀ᶠ y in nhds x, Represents L (F y) (Z y) (G y))
    (hs : good (F x)) (hz : Function.Injective (Z x)) (hc : ∀ a, G x a ≠ 0) (i : Fin r) :
    DifferentiableAt ℝ (fun y => state (F y) (Z y) i) x ∧
      dot (fun y => state (F y) (Z y) i) x t =
        (1/2 : ℂ) * (∑ j, term (Z x) (fderiv ℝ Z x t) (state (F x) (Z x)) i j) +
          ((∑ a, fderiv ℝ G x t a / G x a) * (-1/2)) * state (F x) (Z x) i := by
  obtain ⟨hd,hv⟩ := vary_mu hs hF (Shifted.basis (t := t) i hZ) (lift_eq L hF hZ hG he hc i)
  exact ⟨hd,hv.trans (rate_output _ L _ _ _ _ _ hz)⟩

end SharpPeriods.Roots
