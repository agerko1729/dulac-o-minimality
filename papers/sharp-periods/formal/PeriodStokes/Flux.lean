module

public import PeriodStokes.FTC

@[expose] public section

/-!
# Integrating a partial derivative by Fubini
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f v : RealSpace (n+1) → E}

def splitCoord (i : Fin (n+1)) : RealSpace n × ℝ ≃ᵐ RealSpace (n+1) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm

theorem preserving (i : Fin (n+1)) : MeasurePreserving (splitCoord i) (volume.prod volume) volume :=
  ((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _).comp Measure.measurePreserving_swap

theorem flux (i : Fin (n+1)) {K : NNReal} (hc : LipschitzOnWith K f (simplex (n+1)))
    (hi : IntegrableOn v (simplex (n+1)))
    (hd : ∀ᵐ x : RealSpace (n+1), x ∈ simplex (n+1) →
      DifferentiableAt ℝ f x ∧ fderiv ℝ f x (frame (n+1) i) = v x) :
    ∫ x in simplex (n+1), v x = ∫ y in simplex n, f (top i y) - f (bottom i y) := by
  have hm := (compact_simplex (n+1)).isClosed.measurableSet
  have hn := (compact_simplex n).isClosed.measurableSet
  let a := (simplex (n+1)).indicator v
  let b := a ∘ splitCoord i
  have hb : Integrable b (volume.prod volume) :=
    ((preserving i).integrable_comp_emb (splitCoord i).measurableEmbedding).mpr (hi.integrable_indicator hm)
  have h := Measure.ae_ae_of_ae_prod ((preserving i).quasiMeasurePreserving.ae hd)
  rw [← integral_indicator hm,← integral_indicator hn,← (preserving i).integral_comp']
  change (∫ x, b x ∂volume.prod volume) = _
  rw [integral_prod _ hb]
  apply integral_congr_ae
  filter_upwards [hb.prod_right_ae,h] with y hy hy'
  by_cases hs : y ∈ simplex n
  · let J := Icc 0 (slack y)
    have hj : MapsTo (ins i y) J (simplex (n+1)) := fun t ht => (ins_mem i y t).mpr ⟨hs,ht⟩
    have he : (fun t => b (y,t)) = J.indicator (v ∘ ins i y) := by
      ext t
      change (simplex (n+1)).indicator v (ins i y t) = _
      by_cases ht : t ∈ J
      · rw [indicator_of_mem (hj ht),indicator_of_mem ht]; rfl
      · have hu : ins i y t ∉ simplex (n+1) := fun hu => ht ((ins_mem i y t).mp hu).2
        rw [indicator_of_notMem hu,indicator_of_notMem ht]
    rw [he,integral_indicator measurableSet_Icc,indicator_of_mem hs]
    rw [he,integrable_indicator_iff measurableSet_Icc] at hy
    refine ftc (slack_nonneg hs) (hc.comp (ins_lipschitz i y).lipschitzOnWith hj) hy ?_
    filter_upwards [hy'] with t ht htt
    obtain ⟨hx,hv⟩ := ht (hj htt)
    have he' := hx.hasFDerivAt.comp_hasDerivAt t (ins_deriv i y t)
    rwa [hv] at he'
  · rw [indicator_of_notMem hs]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun t => indicator_of_notMem
      (fun ht => hs ((ins_mem i y t).mp ht).1) _

end SharpPeriods.Stokes
