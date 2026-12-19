module

public import PeriodVolumes.Logic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Lebesgue integrals of functions with a measurable partial graph

Projection is injective on the graph. Thus the domain and the
extension by zero are measurable. Positive and negative subgraphs
can then be used even where the integral is improper.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory
open scoped ENNReal

variable {m : ℕ} {S : Set (RealSpace m)} {f : RealSpace m → ℝ}

theorem measurable_of_graph (h : MeasurableSet (graph S f)) :
    MeasurableSet S ∧ Measurable (S.indicator f) := by
  classical
  have hi : InjOn (Fin.init : RealSpace (m+1) → RealSpace m) (graph S f) := by
    intro x hx y hy he
    refine funext (Fin.lastCases ?_ (fun i => congrFun he i))
    exact hx.2.trans ((congrArg f he).trans hy.2.symm)
  have hproj : Measurable (Fin.init : RealSpace (m+1) → RealSpace m) :=
    (continuous_pi fun i : Fin m => continuous_apply i.castSucc).measurable
  have hm (T : Set ℝ) (hT : MeasurableSet T) : MeasurableSet (S ∩ f ⁻¹' T) := by
    let X := graph S f ∩ {z : RealSpace (m+1) | z (Fin.last m) ∈ T}
    have hx : MeasurableSet X := h.inter (hT.preimage (measurable_pi_apply _))
    have he : S ∩ f ⁻¹' T = Fin.init '' X := by
      ext x
      constructor
      · rintro ⟨hs,ht⟩
        exact ⟨Fin.snoc x (f x),⟨mem_graph.mpr ⟨hs,rfl⟩,by simpa using ht⟩,Fin.init_snoc _ _⟩
      · rintro ⟨z,⟨⟨hs,he⟩,ht⟩,rfl⟩
        exact ⟨hs,show f (Fin.init z) ∈ T from he ▸ ht⟩
    rw [he]
    exact hx.image_of_measurable_injOn hproj (hi.mono inter_subset_left)
  have hs : MeasurableSet S := by simpa using hm univ MeasurableSet.univ
  refine ⟨hs,fun T hT => ?_⟩
  by_cases ht : 0 ∈ T
  · have he : (S.indicator f) ⁻¹' T = (S ∩ f ⁻¹' T) ∪ Sᶜ := by
      ext x; by_cases hx : x ∈ S <;> simp [hx,ht]
    rw [he]
    exact (hm T hT).union hs.compl
  · have he : (S.indicator f) ⁻¹' T = S ∩ f ⁻¹' T := by
      ext x; by_cases hx : x ∈ S <;> simp [hx,ht]
    rw [he]
    exact hm T hT

def subgraph (S : Set (RealSpace m)) (f : RealSpace m → ℝ) : Set (RealSpace (m+1)) :=
  {z | Fin.init z ∈ S ∧ 0 < z (Fin.last m) ∧ z (Fin.last m) < f (Fin.init z)}

theorem volume_subgraph (hs : MeasurableSet S) (hf : Measurable (S.indicator f)) :
    volume (subgraph S f) = ∫⁻ x in S, ENNReal.ofReal (f x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) (Fin.last m)
  have he (z : RealSpace (m+1)) : Prod.swap (e z) = (Fin.init z,z (Fin.last m)) := by
    change (Fin.removeNth (Fin.last m) z,z (Fin.last m)) = _
    rw [Fin.removeNth_last]
  let T := regionBetween (fun _ => 0) (S.indicator f) S
  have ht : MeasurableSet T := measurableSet_regionBetween measurable_const hf hs
  have hu : subgraph S f = (Prod.swap ∘ e) ⁻¹' T := by
    ext z
    simp only [subgraph,mem_ofPred_eq,mem_preimage,Function.comp_apply,he,T,regionBetween,mem_Ioo]
    exact and_congr_right fun hx => by rw [indicator_of_mem hx]
  have hp : MeasurePreserving (Prod.swap ∘ e) volume (volume.prod volume) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ _)
  rw [hu,hp.measure_preimage ht.nullMeasurableSet]
  change volume.prod volume (regionBetween (fun _ => 0) (S.indicator f) S) = _
  rw [volume_regionBetween_eq_lintegral' measurable_const hf hs]
  apply setLIntegral_congr_fun hs
  intro x hx
  simp only [Pi.sub_apply, indicator_of_mem hx, sub_zero]

private theorem norm_parts (y : ℝ) : ENNReal.ofReal ‖y‖ = ENNReal.ofReal y + ENNReal.ofReal (-y) := by
  rcases le_total 0 y with h | h
  · rw [Real.norm_eq_abs,abs_of_nonneg h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),add_zero]
  · rw [Real.norm_eq_abs,abs_of_nonpos h,ENNReal.ofReal_of_nonpos h,zero_add]

private theorem neg_measurable (hf : Measurable (S.indicator f)) : Measurable (S.indicator (-f)) := by
  have he : S.indicator (-f) = -S.indicator f := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he]
  exact hf.neg

theorem integrableOn_iff (hs : MeasurableSet S) (hf : Measurable (S.indicator f)) :
    IntegrableOn f S ↔ volume (subgraph S f) ≠ ⊤ ∧ volume (subgraph S (-f)) ≠ ⊤ := by
  have hg := neg_measurable hf
  have hm : AEMeasurable f (volume.restrict S) :=
    hf.aemeasurable.congr (by filter_upwards [ae_restrict_mem hs] with x hx; exact indicator_of_mem hx f)
  rw [volume_subgraph hs hf,volume_subgraph hs hg]
  change AEStronglyMeasurable f (volume.restrict S) ∧ HasFiniteIntegral f (volume.restrict S) ↔ _
  rw [and_iff_right hm.aestronglyMeasurable,hasFiniteIntegral_iff_norm]
  simp_rw [norm_parts,Pi.neg_apply]
  rw [lintegral_add_left' hm.ennreal_ofReal, ENNReal.add_lt_top, lt_top_iff_ne_top,lt_top_iff_ne_top]

theorem integral_as_volumes (hs : MeasurableSet S) (hf : Measurable (S.indicator f))
    (h : IntegrableOn f S) :
    ∫ x in S, f x = (volume (subgraph S f)).toReal - (volume (subgraph S (-f))).toReal := by
  have hg := neg_measurable hf
  rw [volume_subgraph hs hf,volume_subgraph hs hg]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part h

end SharpPeriods.Volumes
