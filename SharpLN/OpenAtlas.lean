module

public import SharpLN.Atlas

/-!
# Restriction of a sheet atlas to an open subspace

This allows open orthants and open truncated orthants in a cone.
-/

public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set FiberDescent Function
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {g : X → E k}

theorem Chart.restrict {S : Set X} (hs : IsOpen S) (c : Chart g) (x : S)
    (hx : x.val ∈ c.param '' c.V) :
    ∃ d : Chart (S.domRestrict g), x ∈ d.param '' d.V := by
  classical
  let V := c.V ∩ c.param ⁻¹' S
  let z (t : E k) : S := if h : c.param t ∈ S then ⟨c.param t, h⟩ else x
  have he (t : E k) (ht : t ∈ V) : (z t).val = c.param t := by
    have hp : c.param t ∈ S := ht.2
    simp [z, hp]
  have ho : IsOpen V := c.cont.isOpen_inter_preimage c.openV hs
  have hc : ContinuousOn z V :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      ((c.cont.mono inter_subset_left).congr fun _ ht => he _ ht)
  have hi : z '' V = Subtype.val ⁻¹' (c.param '' c.V) := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht.1, (he t ht).symm⟩
    · rintro ⟨t, ht, hty⟩
      have hp : c.param t ∈ S := hty.symm ▸ y.prop
      exact ⟨t, ⟨ht, hp⟩, Subtype.ext ((he t ⟨ht, hp⟩).trans hty)⟩
  have hg : EqOn (S.domRestrict g ∘ z) (g ∘ c.param) V :=
    fun t ht => congrArg g (he t ht)
  have hj : InjOn (S.domRestrict g ∘ z) V := by
    intro u hu v hv huv
    exact c.inject hu.1 hv.1 ((hg hu).symm.trans (huv.trans (hg hv)))
  have hd (t : E k) (ht : t ∈ V) : DifferentiableAt ℝ (S.domRestrict g ∘ z) t :=
    (c.diff t ht.1).congr_of_eventuallyEq (hg.eventuallyEq_of_mem (ho.mem_nhds ht))
  exact ⟨⟨V, z, ho, hi.symm ▸ c.open_image.preimage continuous_subtype_val, hc, hj, hd⟩,
    show x ∈ z '' V from hi.symm ▸ hx⟩

theorem Atlas.restrict [SecondCountableTopology X] (a : Atlas g) {S : Set X}
    (hs : IsOpen S) (hne : S.Nonempty) : Nonempty (Atlas (S.domRestrict g)) := by
  let : Nonempty S := hne.to_subtype
  apply atlas_of_charts
  intro x
  obtain ⟨i, hi⟩ := a.cover x.val
  exact (a.chart i).restrict hs x hi

end SharpLN.Sheets
