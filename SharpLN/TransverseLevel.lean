module

public import SharpLN.ExpCrossingTop

/-!
# Counting one level on a nonsingular curve

Apply local inverse maps of the augmented square system.
The last coordinate gives injective interval charts over
the zero locus of the preceding coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.ExpCrossing

noncomputable section

open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {S : Set X} {f : X → Y × ℝ} {a : Y}

def locus (S : Set X) (f : X → Y × ℝ) (a : Y) := {x ∈ S | (f x).1 = a}

def height (x : locus S f a) := (f x.val).2

omit [T2Space X] in
theorem inverse_patch (hS : IsOpen S) (hc : Continuous (height (S := S) (f := f) (a := a)))
    (x : locus S f a) (e : OpenPartialHomeomorph X (Y × ℝ)) (hx : x.val ∈ e.source)
    (he : ⇑e = f) : ∃ A, x ∈ A ∧ Patch height A ∧ IsOpen (height '' A) ∧
      ∀ V : Set (locus S f a), x ∈ V → IsOpen V → height '' V ∈ 𝓝 (height x) := by
  let v := fun t : ℝ => (a, t)
  let w := e.symm ∘ v
  have hv : Continuous v := continuous_const.prodMk continuous_id
  have hvx : v (height x) = e x.val := by
    rw [he]
    exact Prod.ext x.prop.2.symm rfl
  have hwx : w (height x) = x.val := by rw [show w _ = e.symm (v (height x)) from rfl, hvx, e.left_inv hx]
  have ht : v (height x) ∈ e.target := hvx.symm ▸ e.map_source hx
  have hwc : ContinuousAt w (height x) := (e.symm.continuousAt ht).comp hv.continuousAt
  obtain ⟨b, c, hbc, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (hv.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht))
      (hwc.preimage_mem_nhds (hS.mem_nhds (hwx.symm ▸ x.prop.1))))
  have hwi (t) (ht : t ∈ Ioo b c) : w t ∈ locus S f a ∧ w t ∈ e.source ∧ (f (w t)).2 = t := by
    have hh : f (w t) = (a, t) := by rw [← he]; exact e.right_inv (hi ht).1
    exact ⟨⟨(hi ht).2, congrArg Prod.fst hh⟩, e.symm.map_source (hi ht).1, congrArg Prod.snd hh⟩
  let u (t : Ioo b c) : locus S f a := ⟨w t.val, (hwi _ t.prop).1⟩
  have hu : Continuous u :=
    ((e.symm.continuousOn.comp hv.continuousOn (fun _ h => (hi h).1)).domRestrict).subtype_mk _
  have heq (t : Ioo b c) : height (u t) = t.val := (hwi _ t.prop).2.2
  have hxu : u ⟨height x, hbc⟩ = x := Subtype.ext hwx
  have hA : range u = Subtype.val ⁻¹' e.source ∩ height ⁻¹' Ioo b c := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(hwi _ t.prop).2.1, show height (u t) ∈ Ioo b c by rw [heq]; exact t.prop⟩
    · rintro ⟨hy, h⟩
      have h' : v (height y) = e y.val := by rw [he]; exact Prod.ext y.prop.2.symm rfl
      refine ⟨⟨height y, h⟩, Subtype.ext ?_⟩
      change e.symm (v (height y)) = _
      rw [h', e.left_inv hy]
  have hI : height '' range u = Ioo b c := by
    ext t
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [heq]; exact z.prop
    · intro ht
      exact ⟨u ⟨t, ht⟩, mem_range_self _, heq _⟩
  refine ⟨range u, ⟨_, hxu⟩, ⟨?_, ?_, ?_⟩, hI.symm ▸ isOpen_Ioo, ?_⟩
  · rw [hA]
    exact (e.open_source.preimage continuous_subtype_val).inter (isOpen_Ioo.preimage hc)
  · let _ := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioo (a := b) (b := c))
    exact isPreconnected_range hu
  · rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    rw [heq, heq] at h
    exact congrArg u (Subtype.ext h)
  · intro V hx hV
    have ho := isOpen_Ioo.isOpenMap_subtype_val _ (hV.preimage hu)
    apply mem_of_superset (ho.mem_nhds ⟨⟨height x, hbc⟩, by change u _ ∈ V; rwa [hxu], rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨u t, ht, heq t⟩

theorem fiber_le_components (hS : IsOpen S) (hf : ContinuousOn f S) (a : Y) (b : ℝ)
    (h : ∀ x ∈ locus S f a, ∃ e : OpenPartialHomeomorph X (Y × ℝ), x ∈ e.source ∧ ⇑e = f) :
    {x ∈ S | f x = (a, b)}.encard ≤ ENat.card (ConnectedComponents (locus S f a)) := by
  let u := height (S := S) (f := f) (a := a)
  have hc : Continuous u := (hf.mono (fun _ h => h.1)).domRestrict.snd
  choose e he he' using fun x : locus S f a => h x.val x.prop
  have ht (x : locus S f a) := inverse_patch hS hc x (e x) (he x) (he' x)
  have ho : IsOpenMap u := by
    intro V hV
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, _, _, _, hh⟩ := ht x
    exact hh V hx hV
  have hloc (x : locus S f a) : ∃ A, x ∈ A ∧ Patch u A := by
    obtain ⟨A, hx, ha, _⟩ := ht x
    exact ⟨A, hx, ha⟩
  let v (x : {x ∈ S | f x = (a, b)}) : locus S f a := ⟨x, x.2.1, congrArg Prod.fst x.2.2⟩
  have heq (x : {x ∈ S | f x = (a, b)}) : u (v x) = b := congrArg Prod.snd x.2.2
  apply ENat.card_le_card_of_injective (f := ConnectedComponents.mk ∘ v)
  intro x y hxy
  have hh := injective_on_component hc ho hloc (ConnectedComponents.coe_eq_coe'.mp hxy)
    ((heq x).trans (heq y).symm)
  exact Subtype.ext (congrArg (fun z : locus S f a => z.val) hh)

end

end SharpLN.ExpCrossing
