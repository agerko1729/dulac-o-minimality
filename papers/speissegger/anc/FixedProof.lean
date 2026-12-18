module
public import FixedResidual
public import FixedInput
public import Speissegger.InitialValue

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

open DulacOmin

/-- Only the slope graph on its open domain is required to be globally
subanalytic. The analytic local graph comes from ordinary flow dependence. -/
theorem of_given {D : Set Plane} {f : Plane → ℝ} (ho : IsOpen D)
    (ha : AnalyticOnNhd ℝ f D) (h : Given restrictedField (graph D f))
    (U : Set (ℝ → ℝ)) : Equation (expanded U) D f := by
  let E := (Prod.snd : ℝ × Plane → Plane) ⁻¹' D
  let F := fun z : ℝ × Plane => f z.2
  have hF : Given restrictedField (graph E F) := by
    obtain ⟨n,T,e,ht,he⟩ := h
    let b := (ContinuousLinearMap.snd ℝ ℝ Plane).comp (ContinuousLinearMap.fst ℝ (ℝ × Plane) ℝ)
    let c := b.prod (ContinuousLinearMap.snd ℝ (ℝ × Plane) ℝ)
    refine ⟨n,T,e.comp c,ht,?_⟩
    change c ⁻¹' graph D f = c ⁻¹' (e ⁻¹' T)
    rw [he]
  have hr := InitialValue.endpoint_graph hF (fun _ => ⟨ho,ha.contDiffOn ho.uniqueDiffOn⟩)
  let z := DefMap.var (T := sourceAtoms) (X := Plane × Plane)
  have hd : DefMap sourceAtoms D f := h.global.definable
  exact residual ho ha hd.domain (((DefMap.const (0:ℝ)).pair z).test hr) U

/-- This deduction uses the general endpoint theorem, without invoking
the alternative fixed-field argument over Laurent–Puiseux germs. -/
theorem verified (U : Set (ℝ → ℝ)) : Claim (expanded U) := by
  intro a b V ha
  have hV : AnalyticOnNhd ℝ V (region a b V) := fun p hp =>
    ha p ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩
  have ho : IsOpen (region a b V) := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp.1) ((hV p hp).continuousAt.fst.eventually_ne hp.2)
  have hf : AnalyticOnNhd ℝ (slope V) (region a b V) := by
    intro p hp
    exact (analyticAt_snd.comp (hV p hp)).div (analyticAt_fst.comp (hV p hp)) hp.2
  exact of_given ho hf (given_slope ha) U

end Speissegger.Fixed
