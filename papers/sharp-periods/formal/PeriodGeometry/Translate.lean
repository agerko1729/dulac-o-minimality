module

public import PeriodGeometry.SeriesIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integrating translates along a compact arc

Use a finite cover by convergence balls. The integration sets
can overlap before they are made disjoint.
-/

noncomputable section

set_option autoImplicit false

open Metric Set MeasureTheory
open scoped NNReal ENNReal Topology

namespace SharpPeriods.SeriesIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {u : ℝ → E}

private theorem single_ball {x : E} (hf : AnalyticAt ℂ f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ → E), Continuous u →
      (∀ᵐ t ∂μ, dist (u t) x < δ) → AnalyticAt ℂ (fun z => ∫ t, f (u t + z) ∂μ) 0 := by
  obtain ⟨p,R,hf⟩ := hf
  obtain ⟨b,hb,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf.r_pos
  let r : ℝ≥0 := b/2
  have hr : 0 < r := div_pos (by exact_mod_cast hb) (by norm_num)
  have hR' : ↑(2*r) < R := by rw [show 2*r = b by unfold r; ring]; exact hR
  let δ := (r : ℝ)/2
  have hd : 0 < δ := half_pos (by exact_mod_cast hr)
  refine ⟨δ,hd,?_⟩
  intro μ hμ u hu hv
  let g := fun t => (δ : ℂ)⁻¹ • (u t - x)
  have hg : Continuous g := continuous_const.smul (hu.sub continuous_const)
  have hb' : ∀ᵐ t ∂μ, ‖g t‖ ≤ 1 := by
    filter_upwards [hv] with t ht
    simp only [g, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, ← dist_eq_norm]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using ht.le)
  have hw : ‖((0 : E),(δ : ℂ))‖ < (r : ℝ) := by
    simp only [Prod.norm_mk, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, max_eq_right hd.le]
    unfold δ at hd ⊢
    linarith
  have ha := analytic_of_series hg hb' hf hr hR' hw
  have h : AnalyticAt ℂ (fun z : E => (z, (δ : ℂ))) 0 := analyticAt_id.prod analyticAt_const
  have he (z : E) (t : ℝ) : x + (z + (δ : ℂ) • g t) = u t + z := by
    have hn : (δ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [g, smul_smul, mul_inv_cancel₀ hn, one_smul]
    abel
  simpa only [Function.comp_def, he] using ha.comp (f := fun z : E => (z, (δ : ℂ))) h

theorem compact_translate {K : Set ℝ} (hK : IsCompact K) (hu : Continuous u)
    (hf : ∀ t ∈ K, AnalyticAt ℂ f (u t)) :
    AnalyticAt ℂ (fun z : E => ∫ t in K, f (u t + z)) 0 := by
  classical
  have he : ∀ᶠ z in 𝓝 (0 : E), ∀ t ∈ K, AnalyticAt ℂ f (u t + z) := by
    apply hK.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun p : E × ℝ => u p.2 + p.1) :=
      (hu.comp continuous_snd).add continuous_fst
    exact ((isOpen_analyticAt ℂ f).preimage hc).mem_nhds (by simpa using hf t ht)
  have hi : ∀ᶠ z in 𝓝 (0 : E), IntegrableOn (fun t => f (u t + z)) K := by
    filter_upwards [he] with z hz
    apply ContinuousOn.integrableOn_compact hK
    intro t ht
    exact ((hz t ht).continuousAt.comp (f := fun w => u w + z)
      (hu.add continuous_const).continuousAt).continuousWithinAt
  choose δ hd hlocal using fun t : K => single_ball (hf t t.property)
  let V (t : K) := u ⁻¹' ball (u t) (δ t)
  have ho (t : K) : IsOpen (V t) := isOpen_ball.preimage hu
  have hh : K ⊆ ⋃ t, V t := fun t ht => mem_iUnion_of_mem ⟨t,ht⟩ (mem_ball_self (hd _))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V ho hh
  suffices H : ∀ (s : Finset K) (L : Set ℝ), MeasurableSet L → L ⊆ K → L ⊆ ⋃ i ∈ s, V i →
      AnalyticAt ℂ (fun z : E => ∫ t in L, f (u t + z)) 0 from
    H s K hK.isClosed.measurableSet Subset.rfl hs
  intro a
  induction a using Finset.induction_on with
  | empty =>
    intro L _ _ hL
    have hl : L = ∅ := by simpa using hL
    simp only [hl, setIntegral_empty]
    exact analyticAt_const
  | insert i s _ ih =>
    intro L hL hl hcov
    rw [Finset.set_biUnion_insert] at hcov
    have h₁ : AnalyticAt ℂ (fun z : E => ∫ t in L ∩ V i, f (u t + z)) 0 := by
      have : IsFiniteMeasure (volume.restrict (L ∩ V i)) := isFiniteMeasure_restrict.mpr
        ((measure_mono (inter_subset_left.trans hl)).trans_lt hK.measure_lt_top).ne
      apply hlocal i _ u hu
      filter_upwards [ae_restrict_mem (hL.inter (ho i).measurableSet)] with t ht
      exact ht.2
    have h₂ := ih (L \ V i) (hL.diff (ho i).measurableSet) (sdiff_subset.trans hl)
      (fun t ht => (hcov ht.1).resolve_left ht.2)
    refine (h₁.add h₂).congr ?_
    filter_upwards [hi] with z hz
    exact integral_inter_add_sdiff (ho i).measurableSet (hz.mono_set hl)

end SharpPeriods.SeriesIntegral
