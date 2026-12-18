module

public import SharpLN.Atlas

/-!
# The counting density for the top term of Lemma 2.1

There is no finiteness premise in the extended-valued area identity.
Finite total Jacobian integral suffices to obtain a locally integrable
real density with exact counting almost everywhere.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open FiberDescent Set Function MeasureTheory
open scoped Topology ENNReal

variable {m q k D : ℕ} {b η : ℝ} {p : Piece m k}

/-- Local charts exist in every dimension. -/
theorem smooth_chart (d : Presentation q b η D p) (hlt : η < b) (x : p.source) :
    ∃ c : Chart p.map, x ∈ c.param '' c.V ∧
      ∀ t ∈ c.V, DifferentiableAt ℝ (fun v => (c.param v).val) t := by
  obtain ⟨U, hx, ho, _, hi⟩ := d.local_injection hlt x
  obtain ⟨c⟩ := d.charts x
  have hc : ContinuousOn c.φ c.U :=
    continuousOn_iff_continuous_domRestrict.mpr c.embedded.continuous
  let V := c.U ∩ c.φ ⁻¹' U
  have hv : IsOpen V := hc.isOpen_inter_preimage c.openU ho
  have he : c.φ '' V = c.φ '' c.U ∩ U := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, hz⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, hz⟩
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ⟨ht, hz⟩, rfl⟩
  have hi' : InjOn (p.map ∘ c.φ) V := by
    intro u hu v hv' h
    have ht := hi hu.2 hv'.2 h
    have ht' : (⟨u,hu.1⟩ : c.U) = ⟨v,hv'.1⟩ := c.embedded.injective ht
    exact congrArg Subtype.val ht'
  have hf (t : E k) (ht : t ∈ V) : DifferentiableAt ℝ (fun t => (c.φ t).val) t :=
    (c.smooth.differentiableOn (by simp) t ht.1).differentiableAt (c.openU.mem_nhds ht.1)
  have hd (t : E k) (ht : t ∈ V) : DifferentiableAt ℝ (p.map ∘ c.φ) t := by
    have hg := (d.derivative _ (d.included (c.φ t).prop)).differentiableAt
    rw [d.map_eq]
    exact d.L.differentiableAt.comp t (hg.comp t (hf t ht))
  have ho' : IsOpen (c.φ '' V) := he.symm ▸ c.image_open.inter ho
  refine ⟨⟨V, c.φ, hv, ho', hc.mono inter_subset_left, hi', hd⟩, ?_, hf⟩
  exact ⟨0, ⟨c.zero_mem, by simpa [c.center] using hx⟩, c.center⟩

theorem inverse_chart (d : Presentation q b η D p) (hlt : η < b) (x : p.source) :
    ∃ c : Chart p.map, x ∈ c.param '' c.V := by
  obtain ⟨c, hc, _⟩ := smooth_chart d hlt x
  exact ⟨c, hc⟩

theorem inverse_charts (d : Presentation q b η D p) (hlt : η < b) (hne : p.source.Nonempty) :
    Nonempty (Atlas p.map) := by
  let : Nonempty p.source := hne.to_subtype
  exact atlas_of_charts (inverse_chart d hlt)

namespace Atlas

noncomputable section

variable {X : Type*} [TopologicalSpace X] {g : X → E k} (a : Atlas g)

def area : ℝ≥0∞ :=
  ∑' i, ∫⁻ t in a.domain i, ENNReal.ofReal |(fderiv ℝ (a.map i) t).det|

theorem integral_mass : ∫⁻ y, mass g y = a.area := by
  simpa only [area, mul_one] using a.jacobian (fun _ => 1) measurable_const

include a in
theorem measurable_mass : Measurable (mass g) :=
  a.split.measurable_mass a.measurable_target

theorem ae_finite (h : a.area ≠ ∞) : ∀ᵐ y ∂(volume : Measure (E k)), (g ⁻¹' {y}).Finite := by
  have hc := ae_lt_top a.measurable_mass (a.integral_mass.trans_ne h)
  filter_upwards [hc] with y hy
  apply encard_ne_top_iff.mp
  intro he
  simp [mass, he] at hy

/-- Only finite area is needed to represent the count by an
integrable density. -/
def density (h : a.area ≠ ∞) : Flags.densities (volume : Measure (E k)) :=
  ⟨fun y => (mass g y).toReal,
    (integrable_toReal_of_lintegral_ne_top a.measurable_mass.aemeasurable
      (a.integral_mass.trans_ne h)).locallyIntegrable⟩

theorem ae_count (h : a.area ≠ ∞) : ∀ᵐ y ∂(volume : Measure (E k)),
    (g ⁻¹' {y}).Finite ∧ ((g ⁻¹' {y}).ncard : ℝ) = (a.density h).val y := by
  filter_upwards [a.ae_finite h] with y hy
  refine ⟨hy, ?_⟩
  change ((g ⁻¹' {y}).ncard : ℝ) = (mass g y).toReal
  simp [mass, ← hy.cast_ncard_eq]

end
end Atlas
end SharpLN.Sheets
