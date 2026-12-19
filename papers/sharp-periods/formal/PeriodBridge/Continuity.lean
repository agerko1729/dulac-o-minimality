module

public import PeriodVolumes.Arrangement

@[expose] public section

/-!
# Continuity of the weighted volume at every admissible input

Use the positive part of each label in the numerator. The
maximum in the denominator agrees with the roof on the active
region and stays strictly positive throughout the ball.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN Set Filter MeasureTheory Volumes

variable {m d l : ℕ}
variable {Y : Type} [TopologicalSpace Y]
  (p : Y → Labels m l) (q : Y → RealSpace m → ℝ)

def clipped (s : Y) (x : RealSpace m) :=
  Real.sqrt ((∏ i, max (p s i x) 0) / max (q s x) (q s x - product (p s) x))

omit [TopologicalSpace Y] in
theorem clipped_eq (s : Y) (x : RealSpace m) (hx : x ∈ ballTwo m) :
    clipped p q s x = (active (p s)).indicator (Volumes.weight (p s) (q s)) x := by
  by_cases h : ∀ i, 0 < p s i x
  · rw [indicator_of_mem (show x ∈ active (p s) from ⟨hx,h⟩)]
    have hp : 0 < product (p s) x := Finset.prod_pos fun i _ => h i
    simp only [clipped,max_eq_left (h _).le,max_eq_left (sub_le_self _ hp.le)]
    rfl
  · rw [indicator_of_notMem (fun he => h he.2)]
    push Not at h
    obtain ⟨i,hi⟩ := h
    have ht : (∏ i, max (p s i x) 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_right hi)
    rw [clipped,ht,zero_div,Real.sqrt_zero]

variable {p q} (P : ∀ i, Continuous (fun z : Y × RealSpace m => p z.1 i z.2))
  (Q : Continuous (fun z : Y × RealSpace m => q z.1 z.2))
  {U : Set Y} (H : ∀ s ∈ U, ∀ x ∈ ballTwo m, product (p s) x < q s x)

include P Q H

theorem clipped_continuous {s : Y} (hs : s ∈ U)
    (x : RealSpace m) (hx : x ∈ ballTwo m) : ContinuousAt (fun y => clipped p q y x) s := by
  have hp (i) : Continuous (fun y : Y => p y i x) :=
    (P i).comp
      (show Continuous (fun y : Y => (y,x)) from continuous_id.prodMk continuous_const)
  have hq : Continuous (fun y : Y => q y x) :=
    Q.comp
      (show Continuous (fun y : Y => (y,x)) from continuous_id.prodMk continuous_const)
  have hf : Continuous (fun y : Y => product (p y) x) :=
    continuous_finsetProd _ fun i _ => hp i
  have hg : Continuous (fun y : Y => ∏ i, max (p y i x) 0) :=
    continuous_finsetProd _ fun i _ => (hp i).max continuous_const
  have ht := sub_pos.mpr (H s hs x hx)
  exact (hg.continuousAt.div (hq.max (hq.sub hf)).continuousAt
    (ne_of_gt (ht.trans_le (le_max_right ..)))).sqrt

theorem weighted_continuous [FirstCountableTopology Y] :
    ContinuousOn (fun y => weightedVolume (p y) (q y)) U := by
  intro s hs
  let g (y : Y) := (active (p y)).indicator (Volumes.weight (p y) (q y))
  let b := (ballTwo m).indicator (fun _ => (1 : ℝ))
  have hp (y : Y) (i) : Continuous (p y i) :=
    (P i).comp
      (show Continuous (fun x : RealSpace m => (y,x)) from continuous_const.prodMk continuous_id)
  have hq (y : Y) : Continuous (q y) :=
    Q.comp
      (show Continuous (fun x : RealSpace m => (y,x)) from continuous_const.prodMk continuous_id)
  have hb : Integrable b :=
    (integrableOn_const (finite_two m)).integrable_indicator (measurable_two m)
  have hf (y) : Measurable (g y) :=
    (weight_measurable (hp y) (hq y)).indicator (active_measurable (hp y))
  have ht (x) : ContinuousAt (fun y => g y x) s := by
    by_cases hx : x ∈ ballTwo m
    · simp only [g,← clipped_eq p q _ _ hx]
      exact clipped_continuous P Q H hs x hx
    · have ho (y) : g y x = 0 := indicator_of_notMem (fun h => hx h.1) _
      simp only [ho]
      exact continuousAt_const
  have hv : ContinuousWithinAt (fun y => ∫ x, g y x) U s :=
    tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
      (eventually_mem_nhdsWithin.mono fun y hy => Eventually.of_forall
        (weight_bound (fun x hx => H y hy x hx.1))) hb
      (Eventually.of_forall fun x => (ht x).continuousWithinAt)
  have he (y) : ∫ x, g y x = weightedVolume (p y) (q y) := integral_indicator (active_measurable (hp y))
  simpa only [he] using hv

omit P Q H in
theorem approximation_continuous (m d l : ℕ) : ContinuousOn approximation (admissible m d l) :=
  weighted_continuous continuous_label continuous_roof (fun _ hy x hx => hy.1 x (ball_subset_closed _ hx))

end SharpPeriods.Bridge
