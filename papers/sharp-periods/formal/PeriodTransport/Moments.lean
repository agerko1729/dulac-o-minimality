module

public import PeriodTransport.Polynomial
public import PeriodVolumes.Arrangement

@[expose] public section

/-!
# The connection formula for polynomial moments

The differential at an admissible parameter can be evaluated
using any polynomial lift of the chosen direction. Continuous
families are needed only for the unit lifts.
-/

namespace SharpPeriods.Transport

open Set MeasureTheory Filter MvPolynomial Connection
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Polynomial moments on the positive region of the radius-two ball

The compact-region definition extends each inverse-square-root
factor by zero. Negativity on the sphere identifies this integral
with the integral on the strict positive region.
-/

section Integral

variable {m d q : ℕ}

def Boundary (s : Coeffs m d q) : Prop :=
  ∀ x ∈ Volumes.sphereTwo m, ∃ i, eval x (poly s i) < 0

theorem admissible_boundary {l : ℕ} {s : Volumes.Arrangement m d l}
    (hs : s ∈ Volumes.admissible m d l) : Boundary s :=
  fun x hx => ⟨(0 : Fin (l+1)).castSucc, hs.2 x hx⟩

theorem Boundary.away {s : Coeffs m d q} (hs : Boundary s) :
    Away (Volumes.closedTwo m) (evs (poly s)) := by
  intro x hx
  have hK := Volumes.compact_two m
  have hle : x ∈ Volumes.closedTwo m := hK.isClosed.frontier_subset hx
  have hn : x ∉ Volumes.ballTwo m := by
    intro hb
    have ho : IsOpen (Volumes.ballTwo m) := isOpen_lt (Volumes.square_cont m) continuous_const
    exact hx.2 (interior_maximal (Volumes.ball_subset_closed m) ho hb)
  exact hs x (le_antisymm hle (le_of_not_gt hn))

def region (s : Coeffs m d q) := Volumes.active (evs (poly s))

def quotient (s : Coeffs m d q) (f : Poly m) (x : Space m) :=
  eval x f / Real.sqrt (∏ i, eval x (poly s i))

def pmoment (s : Coeffs m d q) (f : Poly m) :=
  moment (Volumes.closedTwo m) (evs (poly s)) (ev f)

theorem inside {s : Coeffs m d q} {x : Space m} (hx : x ∈ region s) (f : Poly m) :
    ev f x * density (evs (poly s)) x = quotient s f x := by
  unfold quotient density evs ev weight
  rw [Real.sqrt_prod _ (x := fun i => eval x (poly s i)) (fun i _ => (hx.2 i).le),div_eq_mul_inv,Finset.prod_inv_distrib]

theorem outside {s : Coeffs m d q} (hs : Boundary s) {x : Space m}
    (hx : x ∈ Volumes.closedTwo m \ region s) : density (evs (poly s)) x = 0 := by
  by_cases h : x ∈ Volumes.ballTwo m
  · have hh : ¬ ∀ i, 0 < evs (poly s) i x := fun hi => hx.2 ⟨h,hi⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact density_zero _ hi
  · obtain ⟨i,hi⟩ := hs x (le_antisymm hx.1 (le_of_not_gt h))
    exact density_zero _ hi.le

theorem region_measurable (s : Coeffs m d q) : MeasurableSet (region s) :=
  Volumes.active_measurable (fun i => (ev_smooth (poly s i)).continuous)

theorem region_subset (s : Coeffs m d q) : region s ⊆ Volumes.closedTwo m :=
  fun _ hx => Volumes.ball_subset_closed m hx.1

theorem pmoment_eq {s : Coeffs m d q} (hs : Boundary s) (f : Poly m) :
    pmoment s f = ∫ x in region s, quotient s f x := by
  unfold pmoment moment
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Volumes.compact_two m).measurableSet
    (region_subset s) (fun x hx => mul_eq_zero_of_right _ (outside hs hx))]
  exact setIntegral_congr_fun (region_measurable s) (fun _ hx => inside hx f)

theorem pmoment_integrable {U : Set (Coeffs m d q)} (hu : PolyUnits U)
    {s : Coeffs m d q} (hs : s ∈ U) (hb : Boundary s) (f : Poly m) :
    IntegrableOn (fun x => ev f x * density (evs (poly s)) x) (Volumes.closedTwo m) := by
  have hk := Volumes.compact_two m
  apply integrable_moment hk _ (ev_smooth f).continuous
  exact integrable_density hk (fun i => ev_smooth (poly s i)) hb.away ((hu.units _).pointwise hs)

theorem quotient_integrable {U : Set (Coeffs m d q)} (hu : PolyUnits U)
    {s : Coeffs m d q} (hs : s ∈ U) (hb : Boundary s) (f : Poly m) :
    IntegrableOn (quotient s f) (region s) :=
  ((pmoment_integrable hu hs hb f).mono_set (region_subset s)).congr_fun
    (fun _ hx => inside hx f) (region_measurable s)

def functional {U : Set (Coeffs m d q)} (hu : PolyUnits U)
    {s : Coeffs m d q} (hs : s ∈ U) (hb : Boundary s) : Poly m →ₗ[ℝ] ℝ where
  toFun := pmoment s
  map_add' p r := by
    unfold pmoment moment
    simp only [ev,map_add,add_mul]
    exact integral_add (pmoment_integrable hu hs hb p) (pmoment_integrable hu hs hb r)
  map_smul' a p := by
    unfold pmoment moment
    simp [ev,smul_eq_C_mul,mul_assoc,integral_const_mul]

end Integral

/-!
## The connection formula for polynomial moments
-/

section Formula

variable {m d q : ℕ} {U V : Set (Coeffs m d q)} {s v : Coeffs m d q}
  {b : Fin m → Poly m} {c : Fin q → Poly m}

theorem boundary_open : IsOpen {s : Coeffs m d q | Boundary s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have he (x : Space m) (hx : x ∈ Volumes.sphereTwo m) :
      ∀ᶠ z : Coeffs m d q × Space m in 𝓝 (s,x), ∃ i, eval z.2 (poly z.1 i) < 0 := by
    obtain ⟨i,hi⟩ := hs x hx
    have ha : ∀ᶠ z : Coeffs m d q × Space m in 𝓝 (s,x), eval z.2 (poly z.1 i) < 0 :=
      (poly_continuous i).continuousAt.eventually_lt continuousAt_const hi
    exact ha.mono (fun _ h => ⟨i,h⟩)
  change ∀ᶠ t in 𝓝 s, ∀ x ∈ Volumes.sphereTwo m, ∃ i, eval x (poly t i) < 0
  exact (Volumes.compact_sphere m).eventually_forall_of_forall_eventually he

theorem ContinuousPoly.mono {p : Coeffs m d q → Poly m} (hp : ContinuousPoly V p) (h : U ⊆ V) :
    ContinuousPoly U p := by
  obtain ⟨D,hd,hc⟩ := hp
  exact ⟨D,fun s hs => hd s (h hs),fun i => (hc i).mono h⟩

theorem PolyUnits.mono (hp : PolyUnits V) (h : U ⊆ V) : PolyUnits U := by
  intro j
  obtain ⟨b,c,hb,hc,he⟩ := hp j
  exact ⟨b,c,fun k => (hb k).mono h,fun i => (hc i).mono h,fun s hs => he s (h hs)⟩

def Equations.translate (h : Equations (poly s) (poly v) b c) (K : Set (Space m)) :
    Lift K (fiber (labels m d q) s) (variation (labels m d q) s v) where
  b := evs b
  c := evs c
  smooth k := ev_smooth (b k)
  cont i := (ev_smooth (c i)).continuous
  eqn x hx i := by rw [labels_variation]; exact (h.lift K).eqn x hx i

def Equations.vertical (h : Equations (poly s) 0 b c) (K : Set (Space m)) :
    Lift K (evs (poly s)) 0 where
  b := evs b
  c := evs c
  smooth k := ev_smooth (b k)
  cont i := (ev_smooth (c i)).continuous
  eqn x hx i := by
    have hz : evs (0 : Fin q → Poly m) = 0 := by ext; simp [evs,ev]
    have hh := (h.lift K).eqn x hx i
    change evs 0 i x + act (evs b) _ x = evs c i x * _ at hh
    rwa [hz] at hh

theorem varying_derivative (hU : IsOpen U) (hu : PolyUnits U) (hs : s ∈ U) (hb : Boundary s)
    {F : Coeffs m d q × Space m → ℝ} (hf : ContDiff ℝ 1 F) :
    DifferentiableAt ℝ (period (Volumes.closedTwo m) (labels m d q) F) s ∧
      ∀ v b c, Equations (poly s) (poly v) b c →
        fderiv ℝ (period (Volumes.closedTwo m) (labels m d q) F) s v =
          moment (Volumes.closedTwo m) (evs (poly s))
            (transport (evs b) (evs c) (slice F s) (source F s v)) := by
  let W := U ∩ {t | Boundary t}
  have hw : IsOpen W := hU.inter boundary_open
  have h := units_derivative (Volumes.compact_two m) labels_smooth hf hw
    (fun _ ht => Boundary.away ht.2) ((hu.mono inter_subset_left).units _) variation_smooth
    (show s ∈ W from ⟨hs,hb⟩)
  exact ⟨h.1,fun v _ _ hL => h.2 v (hL.translate _)⟩

def fixed (d q : ℕ) (f : Poly m) (z : Coeffs m d q × Space m) := ev f z.2

theorem fixed_smooth (f : Poly m) : ContDiff ℝ 1 (fixed d q f) :=
  (ev_smooth f).comp contDiff_snd

theorem fixed_source (f : Poly m) (s v : Coeffs m d q) : source (fixed d q f) s v = 0 := by
  funext x
  have h := (ds_hasFDerivAt (fixed_smooth f) s x).unique (hasFDerivAt_const (ev f x) s)
  simp [source,h]

theorem pmoment_derivative (hU : IsOpen U) (hu : PolyUnits U) (hs : s ∈ U) (hb : Boundary s)
    (f : Poly m) :
    DifferentiableAt ℝ (fun t => pmoment t f) s ∧
      ∀ v b c, Equations (poly s) (poly v) b c →
        fderiv ℝ (fun t => pmoment t f) s v = pmoment s (operator b c f) := by
  have h := varying_derivative hU hu hs hb (fixed_smooth f)
  refine ⟨h.1,fun v b c hL => ?_⟩
  have he := h.2 v b c hL
  rw [fixed_source f s v] at he
  change _ = moment _ _ (transport (evs b) (evs c) (ev f) 0) at he
  rwa [← operator_eq] at he

theorem pmoment_vertical (hu : PolyUnits U) (hs : s ∈ U) (hb : Boundary s)
    (h : Equations (poly s) 0 b c) : pmoment s (drift b c) = 0 := by
  unfold pmoment
  rw [drift_eq]
  exact vertical_ibp (Volumes.compact_two m) (fun i => ev_smooth (poly s i)) hb.away
    ((hu.units _).pointwise hs) (h.vertical _)

theorem pmoment_operator (hu : PolyUnits U) (hs : s ∈ U) (hb : Boundary s)
    (h : Equations (poly s) 0 b c) (f : Poly m) : pmoment s (operator b c f) = 0 := by
  let hK := Volumes.compact_two m
  have hp := fun i => ev_smooth (poly s i)
  have hi := integrable_density hK hp hb.away ((hu.units _).pointwise hs)
  unfold pmoment
  rw [operator_eq]
  exact vertical_moment hK hp hb.away hi (h.vertical _) (ev_smooth f)

end Formula

end
end SharpPeriods.Transport
