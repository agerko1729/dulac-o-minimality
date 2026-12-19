module

public import PeriodDlog.Locus
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Every point of the principal open lifts to a compact source

At the preimage all of the residual polynomial units take
the value one. This is uniform even for points tending to
the hyperplane at infinity.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset MvPolynomial Matrix Set SharpPeriods.AlgebraicChart

namespace Forms

variable {n p : ℕ} {A : Forms n p} (F : A.Frame)

theorem Frame.lift_scaled (z : Space n) (c : ℂ) (hc : c ≠ 0) (a : Space p)
    (ha : a = A.sorted F.order *ᵥ (c • Fin.snoc z 1)) (hn : ∀ i, a i ≠ 0)
    (hb : ∀ i, ‖a i‖ ≤ 1) (ho : Monotone (fun i => ‖a i‖)) :
    z ∈ point F.map '' (F.compact ∩ F.good) := by
  let v := ratios a
  have ht : tails v = a := tails_ratios a hn
  have hf : F.full v = c • Fin.snoc z 1 := by
    rw [Frame.full,ht,ha,F.pick.inverse (A.sorted_faithful _)]
  have hu (i : Fin p) : eval v (F.unit i) = 1 := by
    have hw : (A.linear *ᵥ F.full v) i = a (F.order.symm i) := by
      rw [hf,ha,sorted_mul,Function.comp_apply,Equiv.apply_symm_apply]
    have hg : eval v (suffix p (F.rank i)) = a (F.order.symm i) := congrFun ht _
    rw [F.factor, hg] at hw
    exact mul_left_cancel₀ (hn _) (hw.trans (mul_one _).symm)
  have hk : v ∈ F.compact := ⟨ratios_le _ hn hb ho, hu⟩
  refine ⟨v, ⟨hk, F.sub hk, ratios_ne _ hn⟩, funext fun j => ?_⟩
  rw [F.point_apply, Frame.lead, hf]
  simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, Fin.snoc_castSucc, mul_one, mul_div_cancel_left₀ _ hc]

def frame (S : A.Select) (σ : Equiv.Perm (Fin p)) : A.Frame := ⟨σ, S σ⟩

theorem cover (S : A.Select) (z : Space n) (hz : z ∈ A.base) :
    ∃ σ, z ∈ point (frame S σ).map '' ((frame S σ).compact ∩ (frame S σ).good) := by
  let w := A.vector z
  let σ := Tuple.sort fun i => ‖w i‖
  have hs : Monotone (fun i => ‖w (σ i)‖) := Tuple.monotone_sort (fun i => ‖w i‖)
  let c : ℂ := ((1+‖w‖ : ℝ) : ℂ)⁻¹
  have hp : 0 < 1+‖w‖ := by positivity
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  let a := fun i => c * w (σ i)
  have ha : a = A.sorted σ *ᵥ (c • Fin.snoc z 1) := by
    rw [mulVec_smul,sorted_mul]; rfl
  refine ⟨σ, (frame S σ).lift_scaled z c hc a ha (fun i => mul_ne_zero hc (hz _)) ?_ ?_⟩
  · intro i
    simp only [a, c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    rw [← div_eq_inv_mul, div_le_one₀ hp]
    exact (norm_le_pi_norm w _).trans (le_add_of_nonneg_left zero_le_one)
  · intro i j h
    simp only [a, norm_mul]
    exact mul_le_mul_of_nonneg_left (hs h) (norm_nonneg c)

end Forms

end SharpPeriods.Dlog
