module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PeriodTransport.Vertical
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transport of the regularized integral

Adding a total spatial divergence replaces the partial derivative
of each singular factor by its bounded logarithmic slope.
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Partial derivatives and integration over a fixed compact set
-/

section Slice

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m q : ℕ} {F : T × Space m → ℝ} {P : Fin q → T × Space m → ℝ}

def slice (F : T × Space m → ℝ) (s : T) (x : Space m) := F (s,x)

def fiber (P : Fin q → T × Space m → ℝ) (s : T) : Labels m q := fun i => slice (P i) s

def ds (F : T × Space m → ℝ) (s : T) (x : Space m) : T →L[ℝ] ℝ :=
  (fderiv ℝ F (s,x)).comp (ContinuousLinearMap.inl ℝ T (Space m))

def variation (P : Fin q → T × Space m → ℝ) (s v : T) : Labels m q :=
  fun i x => ds (P i) s x v

theorem slice_smooth (hf : ContDiff ℝ 1 F) (s : T) : ContDiff ℝ 1 (slice F s) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

theorem fiber_smooth (hp : ∀ i, ContDiff ℝ 1 (P i)) (s : T) (i : Fin q) :
    ContDiff ℝ 1 (fiber P s i) := slice_smooth (hp i) s

theorem ds_continuous (hf : ContDiff ℝ 1 F) : Continuous (fun y : T × Space m => ds F y.1 y.2) :=
  (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem ds_continuous_right (hf : ContDiff ℝ 1 F) (s : T) : Continuous (ds F s) :=
  (ds_continuous hf).comp (continuous_const.prodMk continuous_id)

theorem ds_hasFDerivAt (hf : ContDiff ℝ 1 F) (s : T) (x : Space m) :
    HasFDerivAt (fun t => F (t,x)) (ds F s x) s :=
  (hf.differentiable one_ne_zero (s,x)).hasFDerivAt.comp s
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const x s))

theorem slice_derivative (hf : ContDiff ℝ 1 F) (s : T) (x w : Space m) :
    fderiv ℝ (slice F s) x w = fderiv ℝ F (s,x) (0,w) := by
  have hd : HasFDerivAt (slice F s)
      ((fderiv ℝ F (s,x)).comp (ContinuousLinearMap.inr ℝ T (Space m))) x :=
    (hf.differentiable one_ne_zero (s,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
  rw [hd.fderiv]; rfl

theorem split_derivative (hf : ContDiff ℝ 1 F) (s v : T) (x w : Space m) :
    fderiv ℝ F (s,x) (v,w) = ds F s x v + fderiv ℝ (slice F s) x w := by
  rw [slice_derivative hf]
  change _ = fderiv ℝ F (s,x) (v,0) + fderiv ℝ F (s,x) (0,w)
  rw [← map_add]; simp

variable [FiniteDimensional ℝ T] {K : Set (Space m)}

theorem smooth_integral (hk : IsCompact K) (hf : ContDiff ℝ 1 F) (s : T) :
    HasFDerivAt (fun t => ∫ x in K, F (t,x)) (∫ x in K, ds F s x) s := by
  obtain ⟨B,hB⟩ := ((isCompact_closedBall s 1).prod hk).bddAbove_image
    (ds_continuous hf).norm.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ : Space m => B)
    (closedBall_mem_nhds s zero_lt_one)
    (.of_forall fun t => (slice_smooth hf t).continuous.aestronglyMeasurable)
    ((slice_smooth hf s).continuous.continuousOn.integrableOn_compact hk)
    (ds_continuous_right hf s).aestronglyMeasurable ?_ (integrableOn_const hk.measure_lt_top.ne)
    (.of_forall fun x t _ => ds_hasFDerivAt hf t x)
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx t ht
  exact hB ⟨(t,x),⟨ht,hx⟩,rfl⟩

theorem smooth_integral_apply (hk : IsCompact K) (hf : ContDiff ℝ 1 F) (s v : T) :
    fderiv ℝ (fun t => ∫ x in K, F (t,x)) s v = ∫ x in K, ds F s x v := by
  rw [(smooth_integral hk hf s).fderiv]
  exact ContinuousLinearMap.integral_apply ((ds_continuous_right hf s).continuousOn.integrableOn_compact hk) v

end Slice

/-!
## Transport of the regularized integral
-/

section Approximation

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {m q : ℕ} {F : T × Space m → ℝ} {P : Fin q → T × Space m → ℝ} {K : Set (Space m)}

def integrand (P : Fin q → T × Space m → ℝ) (F : T × Space m → ℝ) (n : ℕ) (z : T × Space m) :=
  F z * rho P n z

def approximant (K : Set (Space m)) (P : Fin q → T × Space m → ℝ) (F : T × Space m → ℝ)
    (n : ℕ) (s : T) := approx K (fiber P s) n (slice F s)

def period (K : Set (Space m)) (P : Fin q → T × Space m → ℝ) (F : T × Space m → ℝ)
    (s : T) := moment K (fiber P s) (slice F s)

def source (F : T × Space m → ℝ) (s v : T) (x : Space m) := ds F s x v

theorem source_continuous (hf : ContDiff ℝ 1 F) (s v : T) : Continuous (source F s v) :=
  (ds_continuous_right hf s).clm_apply continuous_const

theorem integrand_smooth (hp : ∀ i, ContDiff ℝ 1 (P i)) (hf : ContDiff ℝ 1 F) (n : ℕ) :
    ContDiff ℝ 1 (integrand P F n) := hf.mul (rho_smooth P hp n)

variable {s v : T}

def rhs (F : T × Space m → ℝ) (L : Lift K (fiber P s) (variation P s v)) :=
  transport L.b L.c (slice F s) (source F s v)

theorem rhs_continuous (hf : ContDiff ℝ 1 F) (L : Lift K (fiber P s) (variation P s v)) :
    Continuous (rhs F L) :=
  transport_continuous L (slice_smooth hf s) (source_continuous hf s v)

theorem regular_action (hp : ∀ i, ContDiff ℝ 1 (P i)) (hf : ContDiff ℝ 1 F) (n : ℕ)
    (L : Lift K (fiber P s) (variation P s v)) {x : Space m} (hx : x ∈ K) :
    source (integrand P F n) s v x +
      (act L.b (slice (integrand P F n) s) x + integrand P F n (s,x) * divg L.b x) =
      corrected (fiber P s) n (rhs F L) (noise (slice F s) L.c) x * rho (fiber P s) n x := by
  let w := fun k => L.b k x
  have hl i : fderiv ℝ (P i) (s,x) (v,w) = L.c i x * P i (s,x) := by
    rw [split_derivative (hp i)]
    exact L.eqn x hx i
  have hd := rho_derivative (fun i => (hp i).differentiable one_ne_zero (s,x)) hl n
  have he : source (integrand P F n) s v x + act L.b (slice (integrand P F n) s) x =
      fderiv ℝ (integrand P F n) (s,x) (v,w) :=
    (split_derivative (integrand_smooth hp hf n) s v x w).symm
  rw [← add_assoc,he,rhs,corrected_transport]
  unfold integrand
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero _) ((rho_smooth P hp n).differentiable one_ne_zero _)]
  simp only [add_apply,smul_apply,smul_eq_mul,hd,split_derivative hf]
  change _ = (ds F s x v + fderiv ℝ (slice F s) x w +
    F (s,x) * (divg L.b x + ∑ i, beta P n i (s,x) * L.c i x)) * rho P n (s,x)
  ring

variable [FiniteDimensional ℝ T]

theorem approximant_diff (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hf : ContDiff ℝ 1 F) (n : ℕ) : Differentiable ℝ (approximant K P F n) :=
  fun s => (smooth_integral hk (integrand_smooth hp hf n) s).differentiableAt

theorem approximant_derivative (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hf : ContDiff ℝ 1 F) (ha : Away K (fiber P s)) (n : ℕ)
    (L : Lift K (fiber P s) (variation P s v)) :
    fderiv ℝ (approximant K P F n) s v =
      approx K (fiber P s) n (corrected (fiber P s) n (rhs F L) (noise (slice F s) L.c)) := by
  let H := integrand P F n
  have hH := integrand_smooth hp hf n
  have hz : Vanishes K (slice H s) := by
    intro x hx
    filter_upwards [ha.vanishes (fun i => (fiber_smooth hp s i).continuous) n x hx] with y hy
    change F (s,y) * rho (fiber P s) n y = 0
    rw [hy,mul_zero]
  have hI := integral_divergence hk (slice_smooth hH s) hz L.smooth
  have h₁ : IntegrableOn (source H s v) K := (source_continuous hH s v).continuousOn.integrableOn_compact hk
  have h₂ : IntegrableOn (fun x => act L.b (slice H s) x + slice H s x * divg L.b x) K :=
    ((act_continuous (fun k => (L.smooth k).continuous) (slice_smooth hH s)).add
      ((slice_smooth hH s).continuous.mul (divg_continuous L.smooth))).continuousOn.integrableOn_compact hk
  have hd : fderiv ℝ (approximant K P F n) s v = ∫ x in K, source H s v x :=
    smooth_integral_apply hk hH s v
  rw [hd,← add_zero (∫ x in K, source H s v x),← hI,← integral_add h₁ h₂]
  exact setIntegral_congr_fun hk.measurableSet (fun x hx => regular_action hp hf n L hx)

end Approximation

end
end SharpPeriods.Transport
