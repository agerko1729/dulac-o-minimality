module

public import PeriodVolumes.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# A weighted approximation to strict sign volumes

All the test polynomials may vary, including the one defining
the unit ball. Work inside the ball of radius two. Approaching
each test from below gives pointwise convergence even where
a limiting test is identically zero.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Filter
open scoped Topology

variable {m l : ℕ}

def ballTwo (m : ℕ) := {x : RealSpace m | square x < 4}

def closedTwo (m : ℕ) := {x : RealSpace m | square x ≤ 4}

theorem compact_two (m : ℕ) : IsCompact (closedTwo m) := by
  have hsub : closedTwo m ⊆ Icc (fun _ => -2) (fun _ => 2) := by
    intro x hx
    have hi (i : Fin m) : (x i)^2 ≤ 4 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    constructor
    · intro i; change -2 ≤ x i; nlinarith [hi i]
    · intro i; change x i ≤ 2; nlinarith [hi i]
  exact isCompact_Icc.of_isClosed_subset (isClosed_le (square_cont m) continuous_const) hsub

theorem ball_subset_closed (m : ℕ) : ballTwo m ⊆ closedTwo m :=
  fun x hx => (show square x < 4 from hx).le

theorem finite_two (m : ℕ) : volume (ballTwo m) ≠ ⊤ :=
  measure_ne_top_of_subset (ball_subset_closed m) (compact_two m).measure_lt_top.ne

theorem measurable_two (m : ℕ) : MeasurableSet (ballTwo m) :=
  (isOpen_lt (square_cont m) continuous_const).measurableSet

abbrev Labels (m l : ℕ) := Fin l → RealSpace m → ℝ

def active (p : Labels m l) := {x ∈ ballTwo m | ∀ i, 0 < p i x}

def product (p : Labels m l) (x : RealSpace m) := ∏ i, p i x

def weight (p : Labels m l) (q : RealSpace m → ℝ) (x : RealSpace m) :=
  Real.sqrt (product p x / q x)

def weightedVolume (p : Labels m l) (q : RealSpace m → ℝ) :=
  ∫ x in active p, weight p q x

theorem active_measurable {p : Labels m l} (hp : ∀ i, Continuous (p i)) :
    MeasurableSet (active p) := by
  have he : active p = ballTwo m ∩ ⋂ i, {x | 0 < p i x} := by ext; simp [active]
  rw [he]
  exact (measurable_two m).inter (MeasurableSet.iInter fun i =>
    (isOpen_lt continuous_const (hp i)).measurableSet)

theorem weight_measurable {p : Labels m l} {q : RealSpace m → ℝ}
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) : Measurable (weight p q) := by
  have hg : Continuous (product p) := continuous_finsetProd _ fun i _ => hp i
  exact Real.continuous_sqrt.measurable.comp (hg.measurable.div hq.measurable)

theorem weight_bound {p : Labels m l} {q : RealSpace m → ℝ}
    (hq : ∀ x ∈ active p, product p x < q x) (x : RealSpace m) :
    ‖(active p).indicator (weight p q) x‖ ≤ (ballTwo m).indicator (fun _ => 1) x := by
  by_cases hx : x ∈ active p
  · have hp : 0 < product p x := Finset.prod_pos fun i _ => hx.2 i
    have hh := hq x hx
    rw [indicator_of_mem hx, indicator_of_mem hx.1, weight, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have := Real.sqrt_le_sqrt ((div_le_one (hp.trans hh)).mpr hh.le)
    simpa only [Real.sqrt_one] using this
  · rw [indicator_of_notMem hx, norm_zero]
    by_cases hb : x ∈ ballTwo m <;> simp [hb]

theorem integrable_weight {p : Labels m l} {q : RealSpace m → ℝ}
    (hp : ∀ i, Continuous (p i)) (hq : Continuous q) (hu : ∀ x ∈ active p, product p x < q x) :
    IntegrableOn (weight p q) (active p) := by
  have hi : Integrable ((ballTwo m).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (finite_two m)).integrable_indicator (measurable_two m)
  apply (integrable_indicator_iff (active_measurable hp)).mp
  exact hi.mono' ((weight_measurable hp hq).indicator (active_measurable hp)).aestronglyMeasurable
    (Eventually.of_forall (weight_bound hu))

variable {Y : Type*} [TopologicalSpace Y] {U : Set Y} {o : Y}
variable {p : Y → Labels m l} {q : Y → RealSpace m → ℝ}

theorem indicator_limit (x : RealSpace m)
    (hp : ∀ i, Continuous (fun y => p y i x)) (hq : Continuous (fun y => q y x))
    (he : q o x = product (p o) x)
    (hd : ∀ y ∈ U, x ∈ active (p y) → x ∈ active (p o)) :
    Tendsto (fun y => (active (p y)).indicator (weight (p y) (q y)) x) (𝓝[U] o)
      (𝓝 ((active (p o)).indicator (fun _ => 1) x)) := by
  by_cases hx : x ∈ active (p o)
  · rw [indicator_of_mem hx]
    have hv : 0 < product (p o) x := Finset.prod_pos fun i _ => hx.2 i
    have hc : Continuous (fun y => product (p y) x) := continuous_finsetProd _ fun i _ => hp i
    have hw : ContinuousAt (fun y => weight (p y) (q y) x) o :=
      (hc.continuousAt.div hq.continuousAt (he.trans_ne hv.ne')).sqrt
    have ho : weight (p o) (q o) x = 1 := by
      simp only [weight, he, div_self hv.ne', Real.sqrt_one]
    have ht : Tendsto (fun y => weight (p y) (q y) x) (𝓝[U] o) (𝓝 1) := by
      rw [← ho]
      exact hw.continuousWithinAt.tendsto
    apply ht.congr'
    have hi : ∀ᶠ y in 𝓝 o, ∀ i, 0 < p y i x := eventually_all.mpr fun i =>
      continuousAt_const.eventually_lt (hp i).continuousAt (hx.2 i)
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with y hy
    exact (indicator_of_mem (show x ∈ active (p y) from ⟨hx.1,hy⟩) _).symm
  · rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact (indicator_of_notMem (fun hx' => hx (hd y hy hx')) _).symm

/-- The upper polynomial dominates the product on the active
region. Only containment of the active regions is needed below. -/
theorem weighted_limit [FirstCountableTopology Y]
    (hp : ∀ i, Continuous (fun z : Y × RealSpace m => p z.1 i z.2))
    (hq : Continuous (fun z : Y × RealSpace m => q z.1 z.2))
    (he : ∀ x, q o x = product (p o) x)
    (hu : ∀ y ∈ U, ∀ x ∈ active (p y), product (p y) x < q y x)
    (hd : ∀ y ∈ U, active (p y) ⊆ active (p o)) :
    Tendsto (fun y => weightedVolume (p y) (q y)) (𝓝[U] o) (𝓝 (volume (active (p o))).toReal) := by
  have hc (y : Y) (i) : Continuous (p y i) := (hp i).comp (continuous_const.prodMk continuous_id)
  have hq' (y : Y) : Continuous (q y) := hq.comp (continuous_const.prodMk continuous_id)
  let f y := (active (p y)).indicator (weight (p y) (q y))
  let g := (active (p o)).indicator (fun _ => (1 : ℝ))
  let b := (ballTwo m).indicator (fun _ => (1 : ℝ))
  have hb : Integrable b :=
    (integrableOn_const (finite_two m)).integrable_indicator (measurable_two m)
  have hf (y) : Measurable (f y) :=
    (weight_measurable (hc y) (hq' y)).indicator (active_measurable (hc y))
  have ht (x) : Tendsto (fun y => f y x) (𝓝[U] o) (𝓝 (g x)) :=
    indicator_limit x (fun i => (hp i).comp (continuous_id.prodMk continuous_const))
      (hq.comp (continuous_id.prodMk continuous_const)) (he x) (fun y hy hx => hd y hy hx)
  have hv : Tendsto (fun y => ∫ x, f y x) (𝓝[U] o) (𝓝 (∫ x, g x)) :=
    tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun y hy => Eventually.of_forall (weight_bound (hu y hy))) hb
      (Eventually.of_forall ht)
  have hg : ∫ x, g x = (volume (active (p o))).toReal := integral_indicator_one (active_measurable (hc o))
  have hfe (y) : ∫ x, f y x = weightedVolume (p y) (q y) := integral_indicator (active_measurable (hc y))
  simpa only [hg,hfe] using hv

end SharpPeriods.Volumes
