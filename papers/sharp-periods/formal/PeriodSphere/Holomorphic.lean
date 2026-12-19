module

public import PeriodSphere.Compact
public import PeriodSphere.Analytic
public import PeriodSphere.Integral

@[expose] public section

/-!
# A holomorphic scalar on the complex open branch
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter

namespace System

variable {a n q : ℕ} (P : System a n q) (e : Orthant n)

def argument (s : CSpace a) (x : RealSpace n) : CSpace a × CSpace (n+1) :=
  (s,extendReal (direction e x))

def partialDerivative (s : CSpace a) (x : RealSpace n) :=
  (fderiv ℂ P.raw (argument e s x)).comp (ContinuousLinearMap.inl ℂ (CSpace a) (CSpace (n+1)))

theorem argument_continuous : Continuous (Function.uncurry (argument (a := a) e)) :=
  continuous_fst.prodMk (((extendReal_continuous _).comp (direction_continuous _)).comp continuous_snd)

variable {s : CSpace a} {x : RealSpace n}

theorem integrand_continuous (hs : s ∈ P.region) : ContinuousOn (P.integrand s e) (simplex n) := by
  intro x hx
  have h := P.raw_smooth hs (direction_mem e hx)
  have hh : ContinuousAt (argument e s) x :=
    (continuous_const.prodMk ((extendReal_continuous _).comp (direction_continuous e))).continuousAt
  have hd := h.continuousAt.comp_of_eq hh rfl
  exact hd.continuousWithinAt

theorem partial_continuous (hs : s ∈ P.region) (hx : x ∈ simplex n) :
    ContinuousAt (Function.uncurry (P.partialDerivative e)) (s,x) := by
  have h := (P.raw_smooth hs (direction_mem e hx)).continuousAt_fderiv (by simp)
  have hg := h.comp_of_eq ((argument_continuous e).continuousAt (x := (s,x))) rfl
  exact hg.clm_comp continuousAt_const

theorem partial_has (hs : s ∈ P.region) (hx : x ∈ simplex n) :
    HasFDerivAt (fun t => P.integrand t e x) (P.partialDerivative e s x) s := by
  have h := (P.raw_smooth hs (direction_mem e hx)).differentiableAt (by simp)
  have hd := (hasFDerivAt_id (𝕜 := ℂ) s).prodMk (hasFDerivAt_const (extendReal (direction e x)) s)
  exact h.hasFDerivAt.comp s hd

theorem integral_has (hs : s ∈ P.region) :
    HasFDerivAt (fun t => ∫ x in simplex n, P.integrand t e x)
      (∫ x in simplex n, P.partialDerivative e s x) s :=
  differentiate P.region_open (compact_simplex n) (fun _ hu => P.integrand_continuous e hu)
    (fun _ hu _ hv => P.partial_continuous e hu hv) (fun _ hu _ hv => P.partial_has e hu hv) hs

/-- The scalar period is holomorphic on the complex open domain
where all the denominators have positive real part along the
real sphere. -/
theorem period_holomorphic (hs : s ∈ P.region) : DifferentiableAt ℂ P.period s :=
  DifferentiableAt.fun_sum (fun e _ => (P.integral_has e hs).differentiableAt.const_mul _)

end System
end SharpPeriods.Sphere
