module

public import DulacOmin.ResolutionCritical
public import DulacOmin.ResolutionLift

@[expose] public section

/-!
# Pulling back the first integral through a resolution chart

The integral varies off the divisor by openness of the integral in
the plane. Its pullback therefore varies even near the divisor.
An arc has constant label even if it meets the divisor. Indeed the
inverse image of any value other than the label of the divisor is
both open and closed on the arc.
-/

noncomputable section
open Set Function Filter Topology Dulac Dulac.Surface
namespace DulacOmin.Resolution

/-- Local normal-crossing data in an open square. At a smooth point
choose the first coordinate to vanish on the exceptional component. -/
structure NormalProjection (V : Plane → Plane) (U : Set Plane) where
  K : Set Plane
  openK : IsOpen K
  base : 0 ∈ K
  first : ∀ x ∈ K, (0,x.2) ∈ K
  second : ∀ x ∈ K, (x.1,0) ∈ K
  Y : Plane → Plane
  analyticY : AnalyticOnNhd ℝ Y K
  π : Plane → Plane
  analytic : AnalyticOnNhd ℝ π K
  into : MapsTo π K U
  crossing : Bool
  divisor : ∀ x ∈ K, π x = 0 ↔ x.1 = 0 ∨ crossing = true ∧ x.2 = 0
  C : Set Plane
  openC : IsOpen C
  regular : ∀ y ∈ C, V y ≠ 0
  inv : Plane → Plane
  proj_mem : MapsTo π (offDivisor K π) C
  inv_mem : MapsTo inv C (offDivisor K π)
  inv_diff : ∀ y ∈ C, DifferentiableAt ℝ inv y
  left : ∀ x ∈ offDivisor K π, inv (π x) = x
  right : ∀ y ∈ C, π (inv y) = y
  speed : ∀ x ∈ offDivisor K π, ∃ r : ℝ, r ≠ 0 ∧ fderiv ℝ π x (Y x) = r • V (π x)

private theorem extend_label {t : ℝ} (ht : 0 ≤ t) {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 t)) (c : ℝ)
    (h : ∀ a b, 0 ≤ a → a < b → b ≤ t → (∀ s ∈ Icc a b, g s ≠ c) → g a = g b) :
    g 0 = g t := by
  have : PreconnectedSpace (Icc 0 t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h' (v : ℝ) (hv : v ≠ c) : g 0 = v ↔ g t = v := by
    let P := fun s : Icc 0 t => g s = v
    have hloc : IsLocallyConstant P := by
      apply (IsLocallyConstant.iff_eventually_eq P).mpr
      intro s
      have hcont : ContinuousAt (fun u : Icc 0 t => g u) s := hc.domRestrict.continuousAt
      by_cases he : g s = v
      swap
      · filter_upwards [hcont.eventually_ne he] with u hu
        exact propext ⟨fun h => (hu h).elim,fun h => (he h).elim⟩
      have hne : ∀ᶠ u in 𝓝[Icc 0 t] s.val, g u ≠ c :=
        (hc _ s.property).tendsto.eventually (eventually_ne_nhds (he.trans_ne hv))
      obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp hne)
      have heq (u w : Icc 0 t) (hu : u.val ∈ Ioo a b) (hw : w.val ∈ Ioo a b) (hl : u.val < w.val) :
          g u = g w :=
        h _ _ u.property.1 hl w.property.2 fun z hz =>
          hs ⟨hu.1.trans_le hz.1,hz.2.trans_lt hw.2⟩ ⟨u.property.1.trans hz.1,hz.2.trans w.property.2⟩
      filter_upwards [continuous_subtype_val.continuousAt (Ioo_mem_nhds hab.1 hab.2)] with u hu
      have he' : g u = g s := by
        rcases lt_trichotomy u.val s.val with hl | he | hl
        · exact heq u s hu hab hl
        · rw [he]
        exact (heq s u hab hu hl).symm
      exact congrArg (fun a => a = v) he'
    exact iff_of_eq (hloc.apply_eq_of_preconnectedSpace ⟨0,left_mem_Icc.mpr ht⟩ ⟨t,right_mem_Icc.mpr ht⟩)
  by_contra hn
  by_cases h₀ : g 0 = c
  · exact hn ((h' (g t) (fun h => hn (h₀.trans h.symm))).mpr rfl)
  exact hn ((h' (g 0) h₀).mp rfl).symm

namespace NormalProjection
variable {V : Plane → Plane} {U : Set Plane} {F : Plane → ℝ} (D : NormalProjection V U)
  (h : FirstIntegral V U F) {x y : Plane}

theorem per (h : FirstIntegral V U F) (hr : Runs D.Y D.K x y) : F (D.π x) = F (D.π y) := by
  obtain ⟨t,γ,ht,rfl,rfl,hd⟩ := hr
  have hc : ContinuousOn γ (Icc 0 t) := fun _ hs => (hd _ hs).1.continuousAt.continuousWithinAt
  have hcont := (h.cont.comp D.analytic.continuousOn D.into).comp hc (fun _ hs => (hd _ hs).2)
  apply extend_label ht.le hcont (F 0)
  intro a b ha hab hb hne
  have hs : Runs D.Y (offDivisor D.K D.π) (γ a) (γ b) := by
    apply Cone.subarc hab
    intro u hu
    obtain ⟨hd,hm⟩ := hd u (Icc_subset_Icc ha hb hu)
    exact ⟨hd,hm,fun he => hne u hu (congrArg F he)⟩
  have hm := run_image h.analytic (fun _ hx => D.into hx.1)
    (fun _ hx => D.regular _ (D.proj_mem hx)) (fun _ hx => (D.analytic _ hx.1).differentiableAt)
    (fun _ hx => (D.speed _ hx).imp fun _ he => he.2) hs
  rcases hm with he | he | he
  · exact congrArg F he
  · exact h.per he
  exact (h.per he).symm

theorem varies_off (h : FirstIntegral V U F) (hx : x ∈ offDivisor D.K D.π) :
    ∃ᶠ y in 𝓝 x, F (D.π y) ≠ F (D.π x) := by
  intro he
  have he' : ∀ᶠ z in 𝓝 (D.π x), F z = F (D.π x) := by
    have hc := (D.inv_diff _ (D.proj_mem hx)).continuousAt.tendsto
    rw [D.left x hx] at hc
    filter_upwards [D.openC.eventually_mem (D.proj_mem hx),hc.eventually he] with z hz he
    rw [D.right _ hz] at he
    exact not_not.mp he
  have hp : {F (D.π x)} ∈ map F (𝓝 (D.π x)) := he'
  rw [h.open_at _ (D.into hx.1) (D.regular _ (D.proj_mem hx))] at hp
  obtain ⟨z,hz,hne⟩ := ((show ∀ᶠ z in 𝓝[>] (F (D.π x)), F (D.π x) < z from
    eventually_mem_nhdsWithin).and (nhdsWithin_le_nhds hp)).exists
  exact hz.ne' hne

theorem varying (h : FirstIntegral V U F) : Varying D.Y D.K (F ∘ D.π) := by
  refine ⟨D.openK,D.analyticY,h.cont.comp D.analytic.continuousOn D.into,?_,fun hr => D.per h hr⟩
  intro x hx he
  obtain ⟨O,hs,ho,hm⟩ := mem_nhds_iff.mp (Filter.inter_mem (D.openK.mem_nhds hx) he)
  have hd : Dense ({(0:ℝ)}ᶜ ×ˢ {(0:ℝ)}ᶜ) := (dense_compl_singleton _).prod (dense_compl_singleton _)
  obtain ⟨u,hu,hv⟩ := hd.exists_mem_open ho ⟨x,hm⟩
  have hm : u ∈ offDivisor D.K D.π := ⟨(hs hv).1,fun he =>
    ((D.divisor u (hs hv).1).mp he).elim hu.1 (fun he => hu.2 he.2)⟩
  apply D.varies_off h hm
  filter_upwards [ho.eventually_mem hv] with z hz
  exact not_not.mpr ((not_not.mp (hs hz).2).trans (not_not.mp (hs hv).2).symm)

end NormalProjection
end DulacOmin.Resolution
