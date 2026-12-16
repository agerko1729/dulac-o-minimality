module

public import DulacOmin.ResolutionTurns
public import DulacOmin.ResolutionPassage
public import DulacOmin.ReturnDomains

@[expose] public section

/-!
# Polynomial topological saddles

For polynomial fields the arguments of §§7 and 8.2 can be combined.
An orbital chart supplies the crossing and injectivity hypotheses
of the family passage theorem. Neither an index computation nor
resolution of singularities is needed. The chart can vary
arbitrarily between parameter values.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Connector
open Hilbert16.Interior.Bridge

namespace DulacOmin.Resolution

variable {U W H : Set Plane} {V : Plane → Plane} {e : U ≃ₜ W}

theorem OrbitalChart.fewCrossings (h : OrbitalChart V U W e)
    (hu : IsOpen U) (hw : IsOpen W) (ha : AnalyticOnNhd ℝ V U) (hsub : H ⊆ U) :
    Returns.FewCrossings V H := by
  intro γ t hγ h₀ h₁
  have hm : MapsTo γ (Icc 0 t) U := by
    intro s hs
    apply hsub
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact h₀
    rcases hs.2.eq_or_lt with rfl | hs''
    · exact h₁
    exact hγ.inside _ ⟨hs',hs''⟩
  refine ⟨(h.injective ha.continuousOn hγ.deriv hγ.regular hm).mono Ioo_subset_Icc_self,?_⟩
  rintro _ ⟨I,g,v,rfl,hI,hg,hc,ht⟩ hG _
  have hF := h.integral hu hw ha
  have hi := hF.injective_arc hI hg hc (image_subset_iff.mp (hG.trans hsub)) ht
  have hval (r) (hr : r ∈ Ioo 0 t) : chartIntegral e (γ 0) = chartIntegral e (γ r) := by
    apply hF.per
    exact Cone.subarc hr.1 fun s hs =>
      ⟨hγ.deriv s (Icc_subset_Icc_right hr.2.le hs),hm (Icc_subset_Icc_right hr.2.le hs)⟩
  rintro _ ⟨⟨s,hs,rfl⟩,⟨x,hx,he⟩⟩ _ ⟨⟨r,hr,rfl⟩,⟨y,hy,he'⟩⟩
  have hxy : chartIntegral e (g x) = chartIntegral e (g y) := by
    rw [he,he',← hval _ hs,← hval _ hr]
  exact he.symm.trans ((congrArg g (hi hx hy hxy)).trans he')

variable {T : Set Atom} {d : ℕ}

/-- Fiberwise existence of a chart suffices. The chart coordinates
and the open sets on which they are defined need not be definable. -/
theorem chart_domains (hm : SquarePassage T) (hb : Returns.PlanarBound T)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {X : A × Plane → Plane} {D : Set (A × Plane)} (hp : PolynomialFamily d X)
    (hx : DefMap T univ X) (hd : Definable T D)
    (he : ∀ a, (Cone.fibre D a).Nonempty → ∃ (U W : Set Plane) (e : U ≃ₜ W),
      IsOpen U ∧ IsOpen W ∧ Cone.fibre D a ⊆ U ∧ OrbitalChart (fun z => X (a,z)) U W e) :
    Definable T (Cone.reach X D) ∧ ∀ S, Definable T S → Definable T (Cone.hits X D S) := by
  have hc (a) : Returns.FewCrossings (fun z => X (a,z)) (sliceAt D a) := by
    intro γ t hγ h₀ h₁
    obtain ⟨U,W,e,hu,hw,hsub,hr⟩ := he a ⟨γ 0,h₀⟩
    exact hr.fewCrossings hu hw ((hp.analytic a).mono (subset_univ U)) hsub γ t hγ h₀ h₁
  exact ⟨Returns.domain_reach hm hb hp hx hd hc,fun _ hs => Returns.domain_hits hm hb hp hx hd hc hs⟩

theorem OrbitalChart.polynomial (hm : SquarePassage T) (hb : Returns.PlanarBound T)
    {P Q : Poly} (h : OrbitalChart (field P Q) U W e) (hu : IsOpen U) (hw : IsOpen W)
    (hd : Definable T H) (hsub : H ⊆ U) :
    Definable T (Transport.runSet (field P Q) (Cone.regular (field P Q) H)) := by
  let X := fun w : ℝ × Plane => field P Q w.2
  let D := {w : ℝ × Plane | w.2 ∈ H}
  let d := max P.totalDegree Q.totalDegree
  have hp : PolynomialFamily d X := .of_polys
    (fun _ => ⟨P,Q,le_max_left _ _,le_max_right _ _,rfl⟩)
  obtain ⟨p,hp'⟩ := hp 0
  have hX : DefMap T univ X := by
    have heq : X = fun w : ℝ × Plane => coefficientField d (p,w.2) :=
      funext fun w => congrFun hp' w.2
    rw [heq]
    exact ((DefMap.const p).pair DefMap.var.snd).map (coefficientField_definable d)
  have hD : Definable T D := DefMap.var.snd.test hd
  have hr := (chart_domains hm hb hp hX hD (fun _ _ => ⟨U,W,e,hu,hw,hsub,h⟩)).1
  exact ((DefMap.const (0 : ℝ)).pair DefMap.var).test hr

theorem OrbitalChart.polynomial_passage (hm : SquarePassage T) (hb : Returns.PlanarBound T)
    {P Q : Poly} (h : OrbitalChart (field P Q) U W e) (hu : IsOpen U) (hw : IsOpen W)
    {o : Plane} (ho : o ∈ U) :
    ∃ H, IsOpen H ∧ o ∈ H ∧ H ⊆ U ∧ ∀ (s t : Section (field P Q) U) (D : ℝ → ℝ),
      (∀ x ∈ s.interval, D x ∈ t.interval ∧
        Runs (field P Q) (Cone.regular (field P Q) H) (s.curve x) (t.curve (D x))) →
      DefMap T s.interval D := by
  obtain ⟨H,hH,h₀,hD,_,hsub⟩ := Transport.small_open (T := T) (hu.mem_nhds ho)
  have hi := subset_closure.trans hsub
  refine ⟨H,hH,h₀,hi,fun s t D hd => ?_⟩
  have hr := h.polynomial hm hb hu hw hD hi
  have hF := h.integral hu hw ((analytic_field P Q).mono (subset_univ U))
  have hk : Cone.regular (field P Q) H ⊆ U := fun _ hx => hi hx.1
  have he : graphOn s.interval D = {w : Plane | w ∈ s.interval ×ˢ t.interval ∧
      (s.curve w.1,t.curve w.2) ∈ Transport.runSet (field P Q) (Cone.regular (field P Q) H)} := by
    ext w
    constructor
    · rintro ⟨hs,he⟩
      rw [mem_ofPred_eq,mem_prod,← he]
      exact ⟨⟨hs,(hd _ hs).1⟩,(hd _ hs).2⟩
    rintro ⟨⟨hs,ht⟩,hr'⟩
    obtain ⟨hdt,hr''⟩ := hd _ hs
    exact ⟨hs,t.injective hF hdt ht ((hF.per (Cone.runs_mono hr'' hk)).symm.trans
      (hF.per (Cone.runs_mono hr' hk)))⟩
  rw [DefMap,he]
  exact (s.definable.prod t.definable).preimage hr

end DulacOmin.Resolution
