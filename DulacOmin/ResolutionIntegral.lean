module

public import DulacOmin.EndpointsEvent
public import DulacOmin.Cone

@[expose] public section

/-!
# Transverse sections in a topological saddle

The linear saddle has an open continuous first integral, the product
of its coordinates. The integral can be pulled back through an orbital
homeomorphism. In a flow box its restriction to a transversal is
still open. It has no local extremum and is injective on an interval.
The homeomorphism and integral need no definability assumptions.

The flow comes from Alex Gerko's
[`Dulac.GermFlow.analytic_local`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Flow/GermFlow.lean),
adapted there from the FourCycles project. We use the derivative
test in `EndpointsEvent` for the inverse function theorem.
-/

noncomputable section
open Set Filter Function Topology Dulac Dulac.Surface
namespace DulacOmin.Resolution

structure FirstIntegral (V : Plane → Plane) (U : Set Plane) (F : Plane → ℝ) : Prop where
  open_domain : IsOpen U
  analytic : AnalyticOnNhd ℝ V U
  cont : ContinuousOn F U
  open_at : ∀ x ∈ U, V x ≠ 0 → map F (𝓝 x) = 𝓝 (F x)
  per : ∀ {x y}, Runs V U x y → F x = F y

variable {V : Plane → Plane} {U : Set Plane} {F : Plane → ℝ} {σ : ℝ → Plane}

/-- Flowing the points of the transversal in both time directions
parametrizes a neighborhood of the given point. -/
theorem transversal_map (ho : IsOpen U) (hv : AnalyticOnNhd ℝ V U)
    (hper : ∀ {x y}, Runs V U x y → F x = F y) {t : ℝ}
    (hs : ContDiffAt ℝ 1 σ t) (hm : σ t ∈ U) (hd : det (V (σ t)) (deriv σ t) ≠ 0) :
    map (F ∘ σ) (𝓝 t) = map F (𝓝 (σ t)) := by
  let D := fun w : ℝ × Plane => V w.2
  have ha : AnalyticAt ℝ D (0, σ t) := (hv _ hm).comp_of_eq analyticAt_snd rfl
  obtain ⟨flow, W, hW, δ, hδ, hflow⟩ := GermFlow.analytic_local ha
  let B := fun w : Plane => flow ((0, σ w.2), w.1)
  have hw : ∀ᶠ u in 𝓝 t, ((0 : ℝ), σ u) ∈ W :=
    (continuousAt_const.prodMk hs.continuousAt).tendsto.eventually hW
  have hstart : (fun u => B (0, u)) =ᶠ[𝓝 t] σ := hw.mono fun u hu => (hflow (0, σ u) hu).1
  have he : B (0, t) = σ t := hstart.eq_of_nhds
  obtain ⟨hB, ht⟩ := (hflow (0, σ t) hw.self_of_nhds).2 0 ⟨neg_neg_of_pos hδ, hδ⟩
  have hdata : ContDiffAt ℝ 1 (fun w : Plane => (((0:ℝ), σ w.2), w.1)) (0, t) :=
    (contDiffAt_const.prodMk (hs.comp (0, t) contDiffAt_snd)).prodMk contDiffAt_fst
  have hc : ContDiffAt ℝ 1 B (0, t) := hB.contDiffAt.comp (0, t) hdata
  have hL := hc.hasStrictFDerivAt one_ne_zero
  have h₁ : (fderiv ℝ B (0, t)) (1, 0) = V (σ t) := by
    have hh := hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' 0).prodMk
      (hasDerivAt_const 0 t)) rfl
    change HasDerivAt (fun v => B (v,t)) (V (B (0,t))) 0 at ht
    rw [he] at ht
    exact hh.unique ht
  have h₂ : (fderiv ℝ B (0, t)) (0, 1) = -(-deriv σ t) := by
    have hh := hL.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (0:ℝ)).prodMk
      (hasDerivAt_id' t)) rfl
    rw [neg_neg]
    exact hh.unique ((hs.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq hstart)
  have hn : det (V (σ t)) (-deriv σ t) ≠ 0 := by
    rw [show det (V (σ t)) (-deriv σ t) = -det (V (σ t)) (deriv σ t) by simp [det]; ring]
    exact neg_ne_zero.mpr hd
  obtain ⟨L, hLe⟩ := Transport.invertible_columns _ h₁ h₂ hn
  have hmap : map B (𝓝 (0, t)) = 𝓝 (σ t) := by
    rw [← hLe] at hL
    exact hL.map_nhds_eq_of_equiv.trans (congrArg nhds he)
  have hnear : ∀ᶠ w : Plane in 𝓝 (0, t),
      HasDerivAt (fun s => B (s, w.2)) (V (B w)) w.1 ∧ B w ∈ U := by
    have hU : U ∈ 𝓝 (B (0, t)) := he.symm ▸ ho.mem_nhds hm
    filter_upwards [continuousAt_snd.tendsto.eventually hw,
      continuousAt_fst.tendsto.eventually (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ),
      hc.continuousAt.tendsto.eventually hU] with w hw' ht' hu
    exact ⟨((hflow _ hw').2 _ ht').2, hu⟩
  obtain ⟨A, hA, P, hP, hsub⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  have hsame : F ∘ B =ᶠ[𝓝 (0, t)] (F ∘ σ) ∘ Prod.snd := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds hab.1 hab.2) hP,
      continuousAt_snd.tendsto.eventually hstart] with w hw' he'
    change F (B (w.1, w.2)) = F (σ w.2)
    rw [← he']
    have hu {c d : ℝ} (hc' : c ∈ Ioo a b) (hd' : d ∈ Ioo a b) (hcd : c < d) :
        F (B (c, w.2)) = F (B (d, w.2)) :=
      hper (Cone.subarc (u := fun s => B (s, w.2)) hcd fun s hs' =>
        hsub (show (s, w.2) ∈ A ×ˢ P from
          ⟨hI ⟨hc'.1.trans_le hs'.1, hs'.2.trans_lt hd'.2⟩, hw'.2⟩))
    rcases lt_trichotomy w.1 0 with hh | hh | hh
    · exact hu hw'.1 hab hh
    · rw [hh]
    · exact (hu hab hw'.1 hh).symm
  have hehe := map_congr hsame
  rw [← map_map, hmap, ← map_map, map_snd_nhds] at hehe
  exact hehe.symm

theorem FirstIntegral.at_transversal (h : FirstIntegral V U F) {t : ℝ}
    (hs : ContDiffAt ℝ 1 σ t) (hm : σ t ∈ U) (hd : det (V (σ t)) (deriv σ t) ≠ 0) :
    map (F ∘ σ) (𝓝 t) = 𝓝 (F (σ t)) := by
  have hreg : V (σ t) ≠ 0 := fun hz => hd (by simp [det, hz])
  exact (transversal_map h.open_domain h.analytic h.per hs hm hd).trans (h.open_at _ hm hreg)

private theorem no_extremum {g : ℝ → ℝ} {t : ℝ} (h : map g (𝓝 t) = 𝓝 (g t)) :
    ¬ IsLocalExtr g t := by
  rintro (hmin | hmax)
  · have h' : Ici (g t) ∈ 𝓝 (g t) := h ▸ hmin
    obtain ⟨x, hx, hh⟩ := ((show ∀ᶠ x in 𝓝[<] (g t), x < g t from eventually_mem_nhdsWithin).and
      (nhdsWithin_le_nhds h')).exists
    exact hx.not_ge hh
  have h' : Iic (g t) ∈ 𝓝 (g t) := h ▸ hmax
  obtain ⟨x, hx, hh⟩ := ((show ∀ᶠ x in 𝓝[>] (g t), g t < x from eventually_mem_nhdsWithin).and
    (nhdsWithin_le_nhds h')).exists
  exact hx.not_ge hh

private theorem FirstIntegral.injective_interior (h : FirstIntegral V U F) {I : Set ℝ}
    (hI : I.OrdConnected) (hcont : ContinuousOn σ I)
    (hσ : ∀ t ∈ interior I, ContDiffAt ℝ 1 σ t) (hm : MapsTo σ I U)
    (hd : ∀ t ∈ I, det (V (σ t)) (deriv σ t) ≠ 0) : InjOn (F ∘ σ) I := by
  have hc := h.cont.comp hcont hm
  intro a ha b hb he
  by_contra hn
  have hi := hI.uIcc_subset ha hb
  obtain ⟨t, ht, hex⟩ := exists_isLocalExtr_uIoo hn (hc.mono hi) he
  have ht' : t ∈ interior I := interior_maximal (uIoo_subset_uIcc_self.trans hi) isOpen_Ioo ht
  exact no_extremum (h.at_transversal (hσ t ht') (hm (interior_subset ht'))
    (hd t (interior_subset ht'))) hex

theorem FirstIntegral.injective_C1 (h : FirstIntegral V U F) {I : Set ℝ}
    (hI : I.OrdConnected) (hσ : ∀ t ∈ I, ContDiffAt ℝ 1 σ t) (hm : MapsTo σ I U)
    (hd : ∀ t ∈ I, det (V (σ t)) (deriv σ t) ≠ 0) : InjOn (F ∘ σ) I :=
  h.injective_interior hI (fun t ht => (hσ t ht).continuousAt.continuousWithinAt)
    (fun t ht => hσ t (interior_subset ht)) hm hd

/-- Continuity of the velocity along the parameter interval is
sufficient, including when an endpoint belongs to the interval. -/
theorem FirstIntegral.injective_arc (h : FirstIntegral V U F) {I : Set ℝ} {g v : ℝ → Plane}
    (hI : I.OrdConnected) (hg : ∀ t ∈ I, HasDerivAt g (v t) t) (hc : ContinuousOn v I)
    (hu : MapsTo g I U) (htr : ∀ t ∈ I, det (V (g t)) (v t) ≠ 0) : InjOn (F ∘ g) I := by
  have hd : ContDiffOn ℝ 1 g (interior I) := by
    apply (contDiffOn_one_iff_derivWithin isOpen_interior.uniqueDiffOn).mpr
    refine ⟨fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt,
      (hc.mono interior_subset).congr ?_⟩
    exact fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt.derivWithin
      (isOpen_interior.uniqueDiffOn t ht)
  refine h.injective_interior hI (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun _ ht => hd.contDiffAt (isOpen_interior.mem_nhds ht)) hu ?_
  exact fun t ht => by rw [(hg t ht).deriv]; exact htr t ht

theorem FirstIntegral.injective (h : FirstIntegral V U F) {I : Set ℝ}
    (hI : I.OrdConnected) (hσ : AnalyticOnNhd ℝ σ I) (hm : MapsTo σ I U)
    (hd : ∀ t ∈ I, det (V (σ t)) (deriv σ t) ≠ 0) : InjOn (F ∘ σ) I :=
  h.injective_C1 hI (fun t ht => (hσ t ht).contDiffAt) hm hd

end DulacOmin.Resolution
