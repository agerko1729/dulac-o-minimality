module

public import PeriodSphere.Complex
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Differentiation over a fixed compact domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter Metric

variable {a n : ℕ} {U : Set (CSpace a)} {K : Set (RealSpace n)}
  {f : CSpace a → RealSpace n → ℂ} {g : CSpace a → RealSpace n → CSpace a →L[ℂ] ℂ}

/-- Differentiate over a fixed compact domain. A bound for
the derivative comes from a compact parameter neighborhood
and the compact integration domain. -/
theorem differentiate (hU : IsOpen U) (hK : IsCompact K)
    (hf : ∀ t ∈ U, ContinuousOn (f t) K)
    (hg : ∀ t ∈ U, ∀ y ∈ K, ContinuousAt (Function.uncurry g) (t,y))
    (hd : ∀ t ∈ U, ∀ y ∈ K, HasFDerivAt (fun s => f s y) (g t y) t)
    {t : CSpace a} (ht : t ∈ U) :
    HasFDerivAt (fun s => ∫ y in K, f s y) (∫ y in K, g t y) t := by
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ht)
  let B := closedBall t (ρ/2)
  have hb : B ⊆ U := (closedBall_subset_ball (half_lt_self hρ)).trans hsub
  have hc : IsCompact (B ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hw : ContinuousOn (Function.uncurry g) (B ×ˢ K) :=
    fun z hz => (hg _ (hb hz.1) _ hz.2).continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hw
  have hgi : ContinuousOn (g t) K := by
    intro y hy
    have h₀ : ContinuousAt (fun z : RealSpace n => (t,z)) y := continuousAt_const.prodMk continuousAt_id
    have h₁ := (hg t ht y hy).comp_of_eq h₀ rfl
    exact h₁.continuousWithinAt
  have hi (s) (hs : s ∈ U) : IntegrableOn (f s) K := (hf s hs).integrableOn_compact hK
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := f) (F' := g) (bound := fun _ => M)
    (s := B) (closedBall_mem_nhds t (half_pos hρ)) ?_ (hi t ht) (hgi.integrableOn_compact hK).1 ?_
    (continuousOn_const.integrableOn_compact hK) ?_
  · filter_upwards [hU.mem_nhds ht] with s hs
    exact (hi s hs).1
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy s hs
    exact hM (s,y) ⟨hs,hy⟩
  · filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy s hs
    exact hd s (hb hs) y hy
end SharpPeriods.Sphere
