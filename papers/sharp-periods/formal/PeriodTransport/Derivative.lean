module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import PeriodTransport.Approximation

@[expose] public section

/-!
# Fréchet differentiation of the singular period

Uniform bounds are needed only for lifts of a finite frame and for
unit lifts. The formula at any given point holds for every lift
there, without any continuity requirement in the parameter.
-/

namespace SharpPeriods.Transport

open Set Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## From coordinate estimates to an operator norm estimate
-/

section Frame

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {ι : Type*} [Fintype ι]

structure Frame (T ι : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T] [Fintype ι] where
  vec : ι → T
  coord : ι → T →L[ℝ] ℝ
  total : ∀ v, ∑ i, coord i v • vec i = v

namespace Frame

variable (e : Frame T ι)

def assemble (g : ι → ℝ) : T →L[ℝ] ℝ := ∑ i, g i • e.coord i

theorem recover (f : T →L[ℝ] ℝ) : e.assemble (fun i => f (e.vec i)) = f := by
  ext x
  have h := congrArg f (e.total x)
  simpa [assemble,map_sum,map_smul,mul_comm] using h

theorem error_bound (f : T →L[ℝ] ℝ) (g : ι → ℝ) {r : ℝ}
    (h : ∀ i, |f (e.vec i) - g i| ≤ r) :
    dist (e.assemble g) f ≤ (∑ i, ‖e.coord i‖) * r := by
  rw [dist_comm,dist_eq_norm,← e.recover f,assemble,assemble,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul (f (e.vec i)) (g i) (e.coord i),norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem uniformly {S : Set T} {f : ℕ → T → T →L[ℝ] ℝ} {g : T → ι → ℝ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (h : ∀ n s, s ∈ S → ∀ i, |f n s (e.vec i) - g s i| ≤ r n) :
    TendstoUniformlyOn f (fun s => e.assemble (g s)) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hl := hr.const_mul (∑ i, ‖e.coord i‖)
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const hε] with n hn s hs
  exact (e.error_bound _ _ (h n s hs)).trans_lt hn

def ofBasis [FiniteDimensional ℝ T] (b : Module.Basis ι ℝ T) : Frame T ι where
  vec := b
  coord i := (b.coord i).toContinuousLinearMap
  total := b.sum_repr

end Frame

end Frame

/-!
## Fréchet differentiation of the singular period
-/

section Derivative

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {m q : ℕ} {F : T × Space m → ℝ} {P : Fin q → T × Space m → ℝ} {K : Set (Space m)}
  {s v : T}

theorem derivative_limit (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hf : ContDiff ℝ 1 F) (ha : Away K (fiber P s)) (hi : IntegrableOn (density (fiber P s)) K)
    (L : Lift K (fiber P s) (variation P s v)) :
    Tendsto (fun n => fderiv ℝ (approximant K P F n) s v) atTop
      (𝓝 (moment K (fiber P s) (rhs F L))) := by
  have hg := rhs_continuous hf L
  have hh := noise_continuous L (slice_smooth hf s).continuous
  obtain ⟨M,hM⟩ := hk.bddAbove_image (continuous_budget hg hh).continuousOn
  have hd := (deficit_limit hk (fiber_smooth hp s) hi).const_mul M
  rw [mul_zero] at hd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hd
  rw [Real.norm_eq_abs,approximant_derivative hk hp hf ha n L]
  exact corrected_bound hk (fiber_smooth hp s) hi hg hh (fun x hx => hM ⟨x,hx,rfl⟩) n

variable {ι : Type*} [Fintype ι]

structure Bounds (K : Set (Space m)) (P : Fin q → T × Space m → ℝ) (F : T × Space m → ℝ)
    (e : Frame T ι) (U : Set T) where
  C : ℝ
  B : ℝ
  M : ℝ
  M_nonneg : 0 ≤ M
  away : ∀ s ∈ U, Away K (fiber P s)
  control : ∀ s ∈ U, Controlled K (fiber P s) C
  cap : ∀ s ∈ U, ∀ x ∈ K, envelope (fiber P s) x ≤ B
  lifts : ∀ s ∈ U, ∀ i, ∃ L : Lift K (fiber P s) (variation P s (e.vec i)),
    ∀ x ∈ K, budget (rhs F L) (noise (slice F s) L.c) x ≤ M

variable {e : Frame T ι} {U : Set T}

theorem period_derivative (hk : IsCompact K) (hp : ∀ i, ContDiff ℝ 1 (P i))
    (hf : ContDiff ℝ 1 F) (hU : IsOpen U) (d : Bounds K P F e U) (hs : s ∈ U) :
    DifferentiableAt ℝ (period K P F) s ∧
      ∀ v (L : Lift K (fiber P s) (variation P s v)),
        fderiv ℝ (period K P F) s v = moment K (fiber P s) (rhs F L) := by
  classical
  have hi t (ht : t ∈ U) : IntegrableOn (density (fiber P t)) K :=
    integrable_density hk (fiber_smooth hp t) (d.away t ht)
      (fun j => ⟨((d.control t ht).2 j).choose⟩)
  let g (t : T) (i : ι) := if ht : t ∈ U then
    moment K (fiber P t) (rhs F (d.lifts t ht i).choose) else 0
  let r n := d.M * ((q : ℝ) * (4*d.C)^q * volume.real K * d.B * root (eps n))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (root_limit.const_mul ((q : ℝ) * (4*d.C)^q * volume.real K * d.B)).const_mul d.M
  have hu : TendstoUniformlyOn (fun n => fderiv ℝ (approximant K P F n))
      (fun t => e.assemble (g t)) atTop U := by
    refine e.uniformly hr (fun n t ht i => ?_)
    let L := (d.lifts t ht i).choose
    simp only [g,dite_eq_left ht]
    rw [approximant_derivative hk hp hf (d.away t ht) n L]
    exact (corrected_bound hk (fiber_smooth hp t) (hi t ht) (rhs_continuous hf L)
      (noise_continuous L (slice_smooth hf t).continuous) (d.lifts t ht i).choose_spec n).trans
      (mul_le_mul_of_nonneg_left (deficit_bound hk (fiber_smooth hp t) (d.away t ht)
        (d.control t ht) (d.cap t ht) (hi t ht) n) d.M_nonneg)
  have hl t (ht : t ∈ U) : Tendsto (fun n => approximant K P F n t) atTop (𝓝 (period K P F t)) :=
    approx_limit hk (fiber_smooth hp t) (hi t ht) (slice_smooth hf t).continuous
  have hd := hasFDerivAt_of_tendstoUniformlyOn hU hu
    (fun n t _ => (approximant_diff hk hp hf n t).hasFDerivAt) hl hs
  refine ⟨hd.differentiableAt,fun v L => ?_⟩
  rw [hd.fderiv]
  exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
    (hu.tendsto_at hs)) (derivative_limit hk hp hf (d.away s hs) (hi s hs) L)

end Derivative

end
end SharpPeriods.Transport
