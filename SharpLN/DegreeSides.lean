module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Local coorientation along a regular face

Two local defining functions with the same zero locus assign the
same side when their derivatives are positive in a common direction.
The comparison holds in a whole neighborhood, including the face.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {v x : E}

private theorem positive (h : ContDiffAt ℝ 1 f x) (hp : 0 < fderiv ℝ f x v) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z ∧ 0 < fderiv ℝ f z v := by
  have hd : ContinuousAt (fun z => fderiv ℝ f z v) x :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [h.eventually (by simp),hd.tendsto.eventually (lt_mem_nhds hp)] with z hz hz'
  exact ⟨hz.differentiableAt one_ne_zero,hz'⟩

private theorem monotone {a b : ℝ} (h : ∀ t ∈ Icc a b,
    DifferentiableAt ℝ f (x + t • v) ∧ 0 < fderiv ℝ f (x + t • v) v) :
    ContinuousOn (fun t => f (x + t • v)) (Icc a b) ∧
      StrictMonoOn (fun t => f (x + t • v)) (Icc a b) := by
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := by
    have ht' : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (h t ht).1.hasFDerivAt.comp_hasDerivAt t ht'
  have hc : ContinuousOn (fun t : ℝ => f (x + t • v)) (Icc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc _ _) hc ?_⟩
  intro t ht
  rw [(hd _ (interior_subset ht)).deriv]
  exact (h t (interior_subset ht)).2

theorem cooriented (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (hx : f x = 0)
    (he : ∀ᶠ z in 𝓝 x, f z = 0 → g z = 0)
    (hv : 0 < fderiv ℝ f x v) (hw : 0 < fderiv ℝ g x v) :
    ∀ᶠ z in 𝓝 x, (0 < f z ↔ 0 < g z) ∧ (0 ≤ f z ↔ 0 ≤ g z) := by
  let u : E × ℝ → E := fun p => p.1 + p.2 • v
  have ht : Tendsto u (𝓝 (x,0)) (𝓝 x) := by
    have hc : Continuous u := continuous_fst.add (continuous_snd.smul continuous_const)
    simpa [u] using hc.tendsto (x,0)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (ht.eventually ((positive hf hv).and ((positive hg hw).and he)))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hV
  let a := -(r/2)
  let b := r/2
  have ha : a < 0 := neg_neg_of_pos (half_pos hr)
  have hb : 0 < b := half_pos hr
  have hab := (ha.trans hb).le
  have h₀ : (0 : ℝ) ∈ Icc a b := ⟨ha.le,hb.le⟩
  have hl := left_mem_Icc.mpr hab
  have hh := right_mem_Icc.mpr hab
  have hu (z) (hz : z ∈ U) (t) (ht : t ∈ Icc a b) :=
    h (a := (z,t)) ⟨hz,hR (show t ∈ Metric.ball 0 r from by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      dsimp [a,b] at ht
      constructor <;> linarith [ht.1,ht.2])⟩
  have hmx := (monotone (fun t ht => (hu x (mem_of_mem_nhds hU) t ht).1)).2
  have hlo : f (x + a • v) < 0 := by simpa [hx] using hmx hl h₀ ha
  have hhi : 0 < f (x + b • v) := by simpa [hx] using hmx h₀ hh hb
  have hcont (t) (ht : t ∈ Icc a b) : ContinuousAt (fun z => f (z + t • v)) x :=
    ContinuousAt.comp (f := fun z => z + t • v) (hu x (mem_of_mem_nhds hU) t ht).1.1.continuousAt
      (continuousAt_id.add continuousAt_const)
  filter_upwards [hU,(hcont a hl).tendsto.eventually (gt_mem_nhds hlo),
    (hcont b hh).tendsto.eventually (lt_mem_nhds hhi)] with z hz hzlo hzhi
  obtain ⟨hc,hm⟩ := monotone (fun t ht => (hu z hz t ht).1)
  have hn := (monotone (fun t ht => (hu z hz t ht).2.1)).2
  obtain ⟨t,hs,he⟩ := intermediate_value_Icc hab hc ⟨hzlo.le,hzhi.le⟩
  have hfz : f (z + t • v) = 0 := he
  have hgz : g (z + t • v) = 0 := (hu z hz t hs).2.2 he
  have hp := (hm.lt_iff_lt hs h₀).trans (hn.lt_iff_lt hs h₀).symm
  have hq := (hm.le_iff_le hs h₀).trans (hn.le_iff_le hs h₀).symm
  simpa only [zero_smul,add_zero,hfz,hgz] using And.intro hp hq

end

end SharpLN.FiberDescent.Degree
