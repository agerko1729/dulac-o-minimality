module
public import CubicTime
public import CubicData
public import Dulac.TimeChange.Orbit
public import Dulac.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Constancy of the circle and isolation under radial perturbation

As in Speissegger.CycleExample, the maximum of the squared radius on any
competing orbit has to be one. The angular speed on the circle now varies.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cubic
open Question CycleQuestion

def rot (z : Plane) : Plane := (-z.2,z.1)
def around (t : ℝ) : Plane := (Real.cos t,Real.sin t)

theorem around_mem (t : ℝ) : around t ∈ circle := by
  change Real.cos t^2 + Real.sin t^2 = 1
  linarith [Real.sin_sq_add_cos_sq t]

theorem around_range : range around = circle := by
  refine Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact around_mem t) ?_
  rintro ⟨x,y⟩ h
  change x^2+y^2 = 1 at h
  let z : ℂ := ⟨x,y⟩
  have hz : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x*x+y*y = 1
    simpa only [pow_two] using h
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨z.arg,Prod.ext ?_ ?_⟩
  · change Real.cos z.arg = z.re
    simpa only [hn,one_mul] using Complex.norm_mul_cos_arg z
  change Real.sin z.arg = z.im
  simpa only [hn,one_mul] using Complex.norm_mul_sin_arg z

theorem rotates : Dulac.IsPeriodicOrbit rot circle := by
  refine ⟨around,fun t => ?_,⟨_,Real.two_pi_pos,fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)⟩,
    ⟨0,Real.pi,?_⟩,around_range⟩
  · exact (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  intro he
  have hh := congrArg Prod.fst he
  norm_num [around] at hh

theorem regular_ref : Periodic (field false 0) circle := by
  apply rotates.smul (factor_cont false 0).continuousOn
  · intro z _
    change 1 + (z.1^2 + z.2^2) ≠ 0
    positivity
  intro z _
  simp [field,Boundary.velocity,rot]

theorem periodic_cycle (s : Bool) {η : ℝ} (he : 0 < η) :
    Dulac.IsPeriodicOrbit (perturbation s η) circle := by
  let c := fun z => factor s 0 z + if s then η else 0
  have hc : Continuous c := (factor_cont s 0).add continuous_const
  apply rotates.smul hc.continuousOn
  · intro z _
    cases s <;> dsimp [c,factor,normSq] <;> positivity
  intro z hz
  change normSq z = 1 at hz
  simp [perturbation,hz,c,rot]

theorem radius_deriv {γ : ℝ → Plane} {s : Bool} {η t : ℝ}
    (h : HasDerivAt γ (perturbation s η (γ t)) t) :
    HasDerivAt (normSq ∘ γ) (2*η*normSq (γ t)*(1-normSq (γ t))) t := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  apply ((hx.pow 2).add (hy.pow 2)).congr_deriv
  dsimp [perturbation,normSq]
  ring

theorem circle_isolated (s : Bool) {η : ℝ} (he : 0 < η) :
    LimitCycle univ (perturbation s η) circle := by
  have hreg : ContDiff ℝ 1 (perturbation s η) := by
    cases s <;> unfold perturbation factor normSq <;> dsimp <;> fun_prop
  have hc := periodic_cycle s he
  let U := {z | 0 < normSq z}
  have hr : Continuous normSq := (continuous_fst.pow 2).add (continuous_snd.pow 2)
  refine ⟨⟨hc,subset_univ _⟩,U,isOpen_lt continuous_const hr,fun _ hz => ?_,fun D hD' hsub => ?_⟩
  · change 0 < normSq _
    rw [show normSq _ = 1 from hz]
    exact zero_lt_one
  have hD : Dulac.IsPeriodicOrbit (perturbation s η) D := hD'.1
  obtain ⟨z,hz,hmax⟩ := hD.isCompact.exists_isMaxOn hD.isConnected.nonempty hr.continuousOn
  have hp : 0 < normSq z := hsub hz
  have hunit : normSq z = 1 := by
    obtain ⟨γ,hγ,_,_,hk⟩ := hD
    obtain ⟨t,ht⟩ := hk.symm ▸ hz
    have ht' : IsLocalMax (normSq ∘ γ) t :=
      Eventually.of_forall fun a => by
        change normSq (γ a) ≤ normSq (γ t)
        rw [ht]
        exact hmax (hk ▸ mem_range_self a)
    have hh := ht'.hasDerivAt_eq_zero (radius_deriv (hγ t))
    rw [ht] at hh
    have hn : 2*η*normSq z ≠ 0 := by positivity
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)).symm
  exact hD.eq_of_meet hc hreg.locallyLipschitz ⟨z,hz,hunit⟩

theorem approximation : Approximation := by
  intro s
  refine ⟨spiralCoeffs s,cycleCoeffs s,?_,?_,?_,
    ⟨c₀ s,c₁ s,c₂ s,c₃ s,c₄ s,c₅ s,e s,fun _ => ⟨rfl,rfl⟩⟩,
    fun t => ⟨spiral_eq s t,cycle_eq s t⟩,fun η he => ⟨coefficients_ne s he,?_⟩⟩
  · unfold spiralCoeffs
    fun_prop
  · unfold cycleCoeffs
    fun_prop
  · simp [spiralCoeffs,cycleCoeffs]
  rw [cycle_eq]
  exact circle_isolated s he

end Speissegger.Cubic
