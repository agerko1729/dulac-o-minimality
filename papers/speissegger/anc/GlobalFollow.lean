module

public import GlobalFamilyQuestion
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
variable {X : Plane → Plane} {f : ℝ → Plane} {C U : Set Plane} {T ε : ℝ}

/-- Control solutions already known to exist. Stop at the first exit
from a compact neighbourhood before applying Gronwall's inequality. -/
theorem follow (hu : IsOpen U) (hU : ∀ z ∈ U, ContDiffAt ℝ 1 X z)
    (hC : IsCompact C) (hsub : C ⊆ U) (hf : ∀ t, HasDerivAt f (X (f t)) t)
    (hr : ∀ t, f t ∈ C) (he : 0 < ε) (T : ℝ) :
    ∀ᶠ z in 𝓝 (f 0), ∀ g : ℝ → Plane, g 0 = z → (∀ t, HasDerivAt g (X (g t)) t) →
      ∀ t ∈ Icc 0 T, dist (g t) (f t) < ε := by
  obtain ⟨d,hd,hK⟩ := hC.exists_cthickening_subset_open hu hsub
  let K := Metric.cthickening d C
  have hm {x : Plane} {t : ℝ} (h : dist x (f t) < d) : x ∈ K :=
    Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.mpr ⟨_,hr t,h⟩)
  obtain ⟨L,hL⟩ : ∃ L, LipschitzOnWith L X K := by
    apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hC.cthickening
    intro x hx
    obtain ⟨k,V,hV,hk⟩ := (hU x (hK hx)).exists_lipschitzOnWith
    exact ⟨k,V,nhdsWithin_le_nhds hV,hk⟩
  let r := min ε d
  have hnear : ∀ᶠ z in 𝓝 (f 0), dist z (f 0) * Real.exp (L*T) < r :=
    ((continuousAt_id.dist continuousAt_const).mul continuousAt_const).eventually_lt continuousAt_const
      (by simpa [r] using lt_min he hd)
  filter_upwards [hnear] with z hz
  intro g h₀ hg t ht
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun q => (hf q).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun q => (hg q).continuousAt
  by_contra! hh
  let bad := Icc 0 T ∩ {s | r ≤ dist (g s) (f s)}
  have hbad : IsCompact bad := isCompact_Icc.inter_right (isClosed_le continuous_const (cg.dist cf))
  obtain ⟨q,hq,hfirst⟩ := hbad.exists_isMinOn ⟨t,ht,(min_le_left ..).trans hh⟩ continuousOn_id
  have hinside : ∀ s ∈ Ico 0 q, g s ∈ K := by
    intro s hs
    apply hm (t := s)
    by_contra! hk
    exact hs.2.not_ge (hfirst ⟨⟨hs.1,hs.2.le.trans hq.1.2⟩,(min_le_right ..).trans hk⟩)
  have hgoal := dist_le_of_trajectories_ODE_of_mem (v := fun _ => X) (s := fun _ => K)
    (fun _ _ => hL) cg.continuousOn (fun t _ => (hg t).hasDerivWithinAt) hinside
    cf.continuousOn (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => hm (t := t) (by simpa using hd))
    le_rfl q (right_mem_Icc.mpr hq.1.1)
  rw [sub_zero,h₀] at hgoal
  have hb : Real.exp (L*q) ≤ Real.exp (L*T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.1.2 L.coe_nonneg)
  exact (not_lt_of_ge hq.2) ((hgoal.trans (mul_le_mul_of_nonneg_left hb dist_nonneg)).trans_lt hz)

end Speissegger.GlobalSections
