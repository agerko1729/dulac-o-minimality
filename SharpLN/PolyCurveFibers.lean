module

public import SharpLN.PolyLevels
import SharpLN.ExpCrossingTop
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# One-dimensional fibers in Lemma 2.1

In any target dimension the strict angle condition gives an open,
connected neighborhood with injective map at each point. In dimension
one the real order makes the map injective on each component. The
component estimate then gives a polynomial bound on every fiber.
-/

public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set Filter Function
open scoped Topology

variable {m q k D : ℕ} {b η : ℝ} {p : Piece m k}

theorem Presentation.map_continuous (d : Presentation q b η D p) : Continuous p.map := by
  rw [d.map_eq]
  exact continuous_iff_continuousAt.mpr fun x =>
    d.L.continuous.continuousAt.comp
      ((d.smooth x.val (d.included x.property)).continuousAt.comp continuous_subtype_val.continuousAt)

/-- Local injectivity on an open connected neighborhood, in any
dimension. No quantitative bound on the radius is needed. -/
theorem Presentation.local_injection (d : Presentation q b η D p)
    (hlt : η < b) (x : p.source) :
    ∃ U : Set p.source, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧ InjOn p.map U := by
  obtain ⟨c⟩ := d.charts x
  have hx := d.included x.property
  let B := (d.B x.val).comp c.tangent
  let f := d.L.comp ((d.A x.val).comp B)
  have hi : Injective f := by
    have h := coframe_injective d.L (d.A x.val) B d.projection c.rank b η hlt c.angle
      (d.close_A x.val hx) (t := 1) ⟨zero_le_one, le_rfl⟩
    simpa [coframe, f] using h
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have h₁ : HasStrictFDerivAt d.H ((d.A x.val).comp (d.B x.val)) (c.φ 0).val := by
    rw [c.center]
    exact d.derivative _ hx
  have h₂ : HasStrictFDerivAt (p.map ∘ c.φ) (e : E k →L[ℝ] E k) 0 := by
    rw [d.map_eq]
    exact d.L.hasStrictFDerivAt.comp 0 (h₁.comp 0 c.derivative)
  let a := h₂.toOpenPartialHomeomorph (p.map ∘ c.φ)
  have hm : c.U ∩ a.source ∈ 𝓝 0 := (c.openU.inter a.open_source).mem_nhds
    ⟨c.zero_mem, h₂.mem_toOpenPartialHomeomorph_source⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hm
  let V := Metric.ball (0 : E k) r
  have hc : ContinuousOn c.φ V :=
    (continuousOn_iff_continuous_domRestrict.mpr c.embedded.continuous).mono
      (hsub.trans inter_subset_left)
  refine ⟨c.φ '' V, ⟨0, Metric.mem_ball_self hr, c.center⟩, ?_,
    (convex_ball 0 r).isPreconnected.image c.φ hc, ?_⟩
  · let F := fun u : c.U => c.φ u
    have ho : IsOpenMap F := by
      apply c.embedded.isInducing.isOpenMap
      change IsOpen (range (c.U.domRestrict c.φ))
      rw [range_domRestrict]
      exact c.image_open
    have hv : c.φ '' V = F '' (Subtype.val ⁻¹' V) := by
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, (hsub hu).1⟩, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u.val, hu, rfl⟩
    rw [hv]
    exact ho _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ heq
    exact congrArg c.φ (a.injOn (hsub hu).2 (hsub hv).2 heq)

/-- A fiber in dimension one has at most one point in each component. -/
theorem Presentation.one_per_component {p : Piece m 1} (d : Presentation q b η D p)
    (hlt : η < b) {u v : p.source} (hv : v ∈ connectedComponent u)
    (he : p.map v = p.map u) : v = u := by
  let a : E 1 ≃ₜ ℝ := (PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  have hp (x : p.source) : ∃ U, x ∈ U ∧ ExpCrossing.Patch (a ∘ p.map) U := by
    obtain ⟨U, hx, ho, hc, hi⟩ := d.local_injection hlt x
    exact ⟨U, hx, ho, hc, fun _ h₁ _ h₂ heq => hi h₁ h₂ (a.injective heq)⟩
  exact ExpCrossing.injective_on_component (a.continuous.comp d.map_continuous)
    (a.isOpenMap.comp (d.openMap hlt)) hp hv (congrArg a he)

/-- Component reduction for every target value. -/
theorem Presentation.one_count {p : Piece m 1} (d : Presentation q b η D p)
    (hlt : η < b) (y : E 1) :
    (p.map ⁻¹' {y}).encard ≤ ENat.card (ConnectedComponents p.source) := by
  let f : ↥(p.map ⁻¹' {y}) → ConnectedComponents p.source :=
    fun x => ConnectedComponents.mk x.val
  have hi : Injective f := by
    intro u v h
    apply Subtype.ext
    exact d.one_per_component hlt (ConnectedComponents.coe_eq_coe'.mp h) (u.2.trans v.2.symm)
  exact ENat.card_le_card_of_injective hi

/-- Unconditional polynomial fiber bound in dimension one for the
chart and sign presentation of Lemma 2.1. -/
theorem Presentation.one_bound {p : Piece m 1} (d : Presentation q b η D p)
    (hlt : η < b) (y : E 1) :
    (p.map ⁻¹' {y}).encard ≤ (((D + 2) ^ (3 * m + 1) : ℕ) : ℕ∞) :=
  (d.one_count hlt y).trans
    (SignBudget.polynomial_bound (PiLp.homeomorph 2 (fun _ : Fin m => ℝ)) d.piece_cost)

end SharpLN.FiberDescent
