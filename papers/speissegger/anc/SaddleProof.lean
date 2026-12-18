module
public import SaddleBox
public import SaddleSwitch
public import SaddleFrame
public import Speissegger.FamilyAnswer.Language

@[expose] public section
noncomputable section
open Set Filter Metric Topology Dulac Hilbert16 DulacOmin
open Speissegger.FamilyQuestion (expanded names fibre)
namespace Speissegger.Saddle
set_option autoImplicit false

variable {m : ℕ} {V : Param m × Plane → Plane} {D H : Set (Param m × Plane)}

/-- The zero extension makes it impossible for a regular segment
to leave D, including at the endpoints. -/
theorem closed_domain (ho : IsOpen D) (ha : AnalyticOnNhd ℝ V D)
    (hg : D ⊆ Cone.gapLocus V) :
    passages V D H = Returns.chains (D.indicator V) H 1 := by
  ext ⟨a,x,y⟩
  let X := fun z => D.indicator V (a,z)
  have ho' : IsOpen (fibre D a) := ho.preimage (continuous_const.prodMk continuous_id)
  have he (z : Plane) (hz : z ∈ fibre D a) : X =ᶠ[𝓝 z] (fun w => V (a,w)) :=
    eventually_of_mem (ho'.mem_nhds hz) fun w hw => indicator_of_mem (show (a,w) ∈ D from hw) V
  have hd (z : Plane) (hz : z ∈ fibre D a) : DifferentiableAt ℝ X z :=
    ((ha (a,z) hz).comp (analyticAt_const.prod analyticAt_id)).differentiableAt.congr_of_eventuallyEq
      (he z hz)
  have hgap : Cone.Gap X (fibre D a) := by
    intro z hz
    rw [(he z hz).fderiv_eq,← jac_eq (ha (a,z) hz)]
    exact hg hz
  change _ ↔ Returns.Chain X (fibre H a) 1 x y
  constructor
  · rintro ⟨T,η,⟨ht,hd',hn,hi,hc⟩,hx,hy⟩
    have ht' : Returns.Segment X (fibre H a) η 0 T :=
      ⟨ht,fun t hs => (hd' t hs).congr_deriv (he _ (hc t hs)).eq_of_nhds.symm,
          fun t hs => (he _ (hc t hs)).eq_of_nhds.symm ▸ hn t hs, hi⟩
    have k := split hd hgap ht' hc
    change η 0 = x at hx
    change η T = y at hy
    rwa [hx,hy] at k
  intro h
  obtain ⟨T,η,k,hx,hy⟩ := h.travel
  have hh (t) (hs : t ∈ Icc 0 T) : η t ∈ fibre D a := by
    by_contra hn
    exact k.regular t hs (indicator_of_notMem (show (a,η t) ∉ D from hn) V)
  exact ⟨T,η,⟨k.lt,fun t hs => (k.deriv t hs).congr_deriv (he _ (hh t hs)).eq_of_nhds,
    fun t hs h0 => k.regular t hs ((he _ (hh t hs)).eq_of_nhds.trans h0),k.inside,hh⟩,hx,hy⟩

theorem families {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (expanded U)) :
    Families (expanded U) := by
  intro n V a o ha hs
  obtain ⟨e,R,hR,hW,hG⟩ := local_frame ha hs
  refine ⟨e,R,hR,?_⟩
  intro r hr
  let c := (a,e.symm o)
  let B := ball c r
  let D := box a o e r
  let p := DefMap.var (T := sourceAtoms) (X := Param n × Plane)
  let q := DefMap.var (T := sourceAtoms) (X := Param n × Plane × Plane)
  have hb := (good c hr.1).2
  have he : Definable sourceAtoms D :=
    (p.fst.pair (p.snd.apply e.symm.toContinuousLinearMap)).test hb
  have hi : closedBall c r ⊆ closedBall c R := closedBall_subset_closedBall hr.2
  have hwa : AnalyticOnNhd ℝ (frameField e V) (closedBall c r) := fun w hw => hW w (hi hw)
  have hm : Recovery.MonotoneFamily sourceAtoms (B.indicator (frameField e V)) := by
    intro Q _ _ _ f H hf hh i
    exact mono hr.1 hwa hf hh i
  have hd (H : Set (Param n × Plane)) (hH : Definable sourceAtoms H) :
      Definable sourceAtoms (passages V D H) := by
    have hF : Definable sourceAtoms (Cone.frameRegion e H) :=
      (p.fst.pair (p.snd.apply e.toContinuousLinearMap)).test hH
    have hk : Definable sourceAtoms (passages (frameField e V) B (Cone.frameRegion e H)) := by
      rw [closed_domain isOpen_ball (fun z hz => hwa z (ball_subset_closedBall hz))
        (ball_subset_closedBall.trans (hi.trans hG))]
      exact Recovery.global_chains hm hF 1
    dsimp only [D]
    rw [pull_frame]
    exact (q.fst.pair ((q.snd.fst.apply e.symm.toContinuousLinearMap).pair
      (q.snd.snd.apply e.symm.toContinuousLinearMap))).test hk
  refine ⟨names he,names (hd _ p.domain),?_⟩
  intro Y hY
  have hy := hY.definable hL
  exact ⟨names (hd _ hy),names ((hd _ hy.compl).inter ((q.fst.pair q.snd.snd).test hy))⟩

end Speissegger.Saddle
