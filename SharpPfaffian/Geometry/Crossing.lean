module

public import SharpPfaffian.Geometry.CurveGluing
public import SharpPfaffian.Geometry.Model
import DulacOmin.Cone

@[expose] public section

/-!
# Counting transverse intersections

On the parametrized component the form evaluated on the
velocity is continuous and nowhere zero. Only *at the zeros*
does it have to equal the discrepancy derivative.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter Function Module
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m : ℕ} {S : Set (RealSpace m)}
  {t : RealSpace m → Submodule ℝ (RealSpace m)} {i : Fin m}

theorem CurveSheets.unique (h : CurveSheets S t i)
    {f : RealSpace m → ℝ} {r : RealSpace m → RealSpace m →L[ℝ] ℝ}
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hr : ∀ x ∈ S, ContinuousAt r x)
    (he : ∀ x ∈ S, f x = 0 → fderiv ℝ f x = r x)
    (hn : ∀ x ∈ S, ∀ v ∈ t x, r x v = 0 → v = 0)
    {x y : S} (hy : y ∈ connectedComponent x) (hx₀ : f x = 0) (hy₀ : f y = 0) : x = y := by
  obtain ⟨u,hu⟩ := h.parametrization x
  let I := projection S i '' connectedComponent x
  let R (s : ℝ) := r (u s) (deriv u s)
  have hI : IsPreconnected I :=
    isPreconnected_connectedComponent.image _ projection_continuous.continuousOn
  have hs (s : ℝ) (hs : s ∈ I) :
      u s ∈ S ∧ ContDiffAt ℝ 1 u s ∧ deriv u s ∈ t (u s) ∧ deriv u s i = 1 := by
    obtain ⟨z,hz,rfl⟩ := hs
    change u (z.val i) ∈ S ∧ _
    obtain ⟨he,hd,ht,hv⟩ := hu z hz
    exact ⟨he.symm ▸ z.prop,hd,he.symm ▸ ht,hv⟩
  have hR : ContinuousOn R I := by
    intro s ht
    obtain ⟨ha,hb,_,_⟩ := hs s ht
    have hder : ContinuousAt (deriv u) s := by
      have hh : ContinuousAt (fun a => fderiv ℝ u a 1) s :=
        (hb.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      simpa only [fderiv_apply_one_eq_deriv] using hh
    exact (((hr _ ha).comp hb.continuousAt).clm_apply hder).continuousWithinAt
  have hN (s : ℝ) (ht : s ∈ I) : R s ≠ 0 := by
    obtain ⟨ha,_,hb,hc⟩ := hs s ht
    intro he
    rw [hn _ ha _ hb he] at hc
    exact zero_ne_one hc
  have hsign : ∃ e : ℝ, e ≠ 0 ∧ ∀ s ∈ I, 0 < e * R s := by
    by_cases hh : ∃ s ∈ I, 0 < R s
    · obtain ⟨b,hb,hb'⟩ := hh
      refine ⟨1,one_ne_zero,fun a ha => ?_⟩
      rw [one_mul]
      by_contra! hle
      obtain ⟨s,hs,he⟩ := (hI.image R hR).ordConnected.out
        (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ⟨hle,hb'.le⟩
      exact hN s hs he
    · push Not at hh
      refine ⟨-1,by simp,fun s hs => ?_⟩
      rw [neg_one_mul,neg_pos]
      exact (hh s hs).lt_of_ne (hN s hs)
  obtain ⟨e,he',hpos⟩ := hsign
  let F := fun s => e * f (u s)
  have hd (s : ℝ) (ht : s ∈ I) :
      HasDerivAt F (e * fderiv ℝ f (u s) (deriv u s)) s :=
    ((hf _ (hs s ht).1).hasFDerivAt.comp_hasDerivAt _
      ((hs s ht).2.1.differentiableAt one_ne_zero).hasDerivAt).const_mul e
  have hlt {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (ha₀ : F a = 0) (hb₀ : F b = 0) : ¬ a < b := by
    intro hab
    have hsub := hI.ordConnected.out ha hb
    have hp : 0 < F b := DulacOmin.Cone.positive_after hab
      (fun s ht => (hd s (hsub ht)).continuousAt.continuousWithinAt) (by
        intro s ht hz
        have hh := hd s (hsub ht)
        rw [he _ (hs _ (hsub ht)).1 ((mul_eq_zero.mp hz).resolve_left he')] at hh
        exact ⟨_,hpos _ (hsub ht),hh⟩) ha₀.ge
    exact hp.ne' hb₀
  have ha : x.val i ∈ I := ⟨x,mem_connectedComponent,rfl⟩
  have hb : y.val i ∈ I := ⟨y,hy,rfl⟩
  have ha' : F (x.val i) = 0 := by simp only [F,(hu x mem_connectedComponent).1,hx₀,mul_zero]
  have hb' : F (y.val i) = 0 := by simp only [F,(hu y hy).1,hy₀,mul_zero]
  exact h.inj x mem_connectedComponent hy
    (le_antisymm (le_of_not_gt (hlt hb ha hb' ha')) (le_of_not_gt (hlt ha hb ha' hb')))

theorem discrete_sheets (hc : ∀ x ∈ S, ∃ k, Nonempty (LocalSheet S t k x))
    (hz : ∀ x ∈ S, t x = ⊥) : DiscreteTopology S := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => isOpen_iff_mem_nhds.mpr ?_
  rintro y rfl
  obtain ⟨k,⟨c⟩⟩ := hc _ y.prop
  filter_upwards [(eventually_nhds_subtype_iff S y _).mpr (sheet_isolated c hz)] with z he
  exact Subtype.ext he

theorem transverse_sheets
    (hc : ∀ x ∈ S, ∃ k, Nonempty (LocalSheet S t k x))
    (hl : ∀ x ∈ S, ∀ y ∈ S, CoordinateRanks.label (t x) = CoordinateRanks.label (t y))
    {r : RealSpace m → RealSpace m →L[ℝ] ℝ}
    (hn : ∀ x ∈ S, ∀ v ∈ t x, r x v = 0 → v = 0) :
    DiscreteTopology S ∨ ∃ i, CurveSheets S t i := by
  classical
  by_cases hz : ∀ x ∈ S, ∀ v ∈ t x, v = 0
  · exact .inl (discrete_sheets hc fun x hx => bot_unique (hz x hx))
  push Not at hz
  obtain ⟨x,hx,v,hv,hv'⟩ := hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv'
  have ha : CoordinateRanks.label (t x) (∅,i) := ⟨v,by rwa [CoordinateRanks.cut_empty],hi⟩
  refine .inr ⟨i,fun y => ?_⟩
  obtain ⟨w,hw,hw'⟩ := (hl _ hx _ y.prop) ▸ ha
  change w i ≠ 0 at hw'
  rw [CoordinateRanks.cut_empty] at hw
  obtain ⟨k,⟨c⟩⟩ := hc _ y.prop
  refine curve_chart c i (fun z hz => (CoordinateRanks.dimension (hl z hz _ y.prop)).le)
    ⟨(w i)⁻¹ • w,(t y).smul_mem _ hw,inv_mul_cancel₀ hw'⟩ ?_
  intro a ha hai
  have hh : r y (r y w • a - r y a • w) = 0 := by
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have he := hn _ y.prop _ ((t y).sub_mem ((t y).smul_mem _ ha) ((t y).smul_mem _ hw)) hh
  have hv := congrFun he i
  have hz' : r y a * w i = 0 := by
    simpa [hai] using hv
  exact hn _ y.prop a ha ((mul_eq_zero.mp hz').resolve_right hw')

end
end SharpLN.Triangular
