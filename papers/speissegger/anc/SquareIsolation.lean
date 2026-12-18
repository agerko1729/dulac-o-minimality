module
public import SquareStatement
public import SquareEnergy
public import Speissegger.CycleAnswer

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

variable {h : ℝ}

theorem gradient_ne {z : Plane} (hz : z ∈ box) (hlt : H z < 1/16) : gradient z ≠ 0 := by
  intro he
  have hx := (mul_eq_zero.mp (show (1-2*z.1)*f z.2 = 0 from congrArg Prod.fst he)).resolve_right (fp hz.2).ne'
  have hy := (mul_eq_zero.mp (show f z.1*(1-2*z.2) = 0 from congrArg Prod.snd he)).resolve_left (fp hz.1).ne'
  have h₁ : z.1 = 1/2 := by linarith
  have h₂ : z.2 = 1/2 := by linarith
  norm_num [H,h₁,h₂,f] at hlt

theorem unfold_deriv {η : ℝ → Plane} {t : ℝ} (hd : HasDerivAt η (unfoldField h (η t)) t) :
    HasDerivAt (H ∘ η)
      (h * (h-H (η t)) * ((gradient (η t)).1^2 + (gradient (η t)).2^2)) t := by
  exact (energy hd).congr_deriv (by dsimp [unfoldField,velocity]; ring)

/-- A periodic orbit in the punctured square meets the prescribed level at
    its maximum energy. Uniqueness then identifies the two whole orbits. -/
theorem isolation (hh : h ∈ Ioo (0:ℝ) (1/16)) (hc : Dulac.IsPeriodicOrbit (unfoldField h) (level h)) :
    LimitCycle univ (unfoldField h) (level h) := by
  have hreg : ContDiff ℝ 1 (unfoldField h) := by unfold unfoldField velocity gradient H f; fun_prop
  have hr : Continuous H := by unfold H f; fun_prop
  let U := box ∩ {z | H z < 1/16}
  have ho : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt hr continuous_const)
  apply limit_iff.mpr
  refine ⟨hc,U,ho,fun z hz => ⟨hz.1,hz.2.trans_lt hh.2⟩,fun D hD hsub => ?_⟩
  obtain ⟨z,hz,hmax⟩ := hD.isCompact.exists_isMaxOn hD.isConnected.nonempty hr.continuousOn
  have hn := gradient_ne (hsub hz).1 (hsub hz).2
  have hsq : (gradient z).1^2 + (gradient z).2^2 ≠ 0 := by
    intro eq
    apply hn
    apply Prod.ext <;> dsimp <;> nlinarith [sq_nonneg (gradient z).1,sq_nonneg (gradient z).2]
  have hval : H z = h := by
    obtain ⟨η,hη,_,_,hk⟩ := hD
    obtain ⟨t,ht⟩ := hk.symm ▸ hz
    have ht' : IsLocalMax (H ∘ η) t :=
      Eventually.of_forall fun s => by
        change H (η s) ≤ H (η t)
        rw [ht]
        exact hmax (hk ▸ mem_range_self s)
    have he := ht'.hasDerivAt_eq_zero (unfold_deriv (hη t))
    rw [ht] at he
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hsq)).resolve_left hh.1.ne')).symm
  exact hD.eq_of_meet hc hreg.locallyLipschitz ⟨z,hz,(hsub hz).1,hval⟩

end Speissegger.Square
