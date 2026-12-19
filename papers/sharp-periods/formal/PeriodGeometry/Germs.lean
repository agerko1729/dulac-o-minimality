module

public import PeriodGeometry.Local
public import PeriodGeometry.GridSigns

@[expose] public section

/-!
# From base germs to sector germs

Compose local sections of the original square system with
the coordinate covering map. This works on arbitrary preimages
and in the presence of extra test variables.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes SharpPeriods.Boxes.Cover
open scoped Topology

namespace SharpPeriods.Horizontal.System

variable {n s r a : ℕ} {R : ℝ} (S : System n s r R)

/-- A horizontal vector on an open part of the regular locus,
in the original mixed coordinates. -/
def BaseSection (U : Set (Space n)) (X : Space n → Vector r) : Prop :=
  HolVec X U ∧ ∀ z ∈ U, ∀ j k, mixed s (fun y => X y k) z j = (S.left j z *ᵥ X z) k

theorem BaseSection.lifted {U : Set (Space n)} {X : Space n → Vector r} (h : S.BaseSection U X) :
    Section (proj s ⁻¹' U) S.lifted (fun w => X (proj s w)) := by
  have ha : HolVec (fun w => X (proj s w)) (proj s ⁻¹' U) :=
    fun k w hw => (h.1 k _ hw).comp (Cover.proj_analytic s w)
  refine ⟨ha,fun j w hw => funext fun k => ?_⟩
  have he := direction_eq_of_slice (ha k _ hw).differentiableAt j
    (proj_deriv (h.1 k _ hw).differentiableAt j)
  exact he.trans (h.2 _ hw j k)

variable {α : Type*} [TopologicalSpace α]

/-- The given values agree locally with horizontal germs wherever
the parameters map to the regular inner disc. -/
def Branch (W : Set α) (z : α → Space n) (v : α → Vector r) : Prop :=
  ∀ x ∈ W, z x ∈ regularDisc n s 1 → ∃ U, IsOpen U ∧ U ⊆ regularDisc n s R ∧ z x ∈ U ∧
    ∃ X, S.BaseSection U X ∧ ∀ᶠ y in 𝓝[W] x, v y = X (z y)

theorem Branch.lift {W T : Set α} {z w : α → Space n} {v : α → Vector r}
    (hb : S.Branch W z v) (hs : T ⊆ W) (hw : ContinuousOn w T)
    (hz : ∀ x ∈ T, z x ∈ regularDisc n s 1) (he : ∀ x ∈ T, proj s (w x) = z x) :
    S.LocalSection T w v := by
  have hp : Continuous (proj (n := n) s) := continuous_iff_continuousAt.mpr fun w =>
    (Cover.proj_analytic s w).continuousAt
  refine ⟨hw,fun x hx => ?_⟩
  obtain ⟨U,ho,hu,hz,X,hX,hv⟩ := hb x (hs hx) (hz x hx)
  refine ⟨proj s ⁻¹' U,ho.preimage hp,fun _ ht => (hu ht).1,?_,_,hX.lifted S,?_⟩
  · simpa only [mem_preimage,he _ hx] using hz
  · filter_upwards [hv.filter_mono (nhdsWithin_mono x hs),self_mem_nhdsWithin] with y hy ht
    rwa [he _ ht]

theorem Branch.sector {W : Set (RealSpace (a+(n+n)))} {v : RealSpace (a+(n+n)) → Vector r}
    (hb : S.Branch W Grid.join v) (b : Grid.Index s) :
    S.LocalSection (Grid.restrict S.axes b W) (fun w => Grid.lift b (Grid.join w)) v := by
  refine hb.lift S (fun _ hw => hw.1) ?_ ?_ ?_
  · intro x hx
    exact ((Grid.lift_analytic S.axes b _ hx.2.2).continuousAt.comp
      Grid.join_continuous.continuousAt).continuousWithinAt
  · exact fun _ hx => ⟨hx.2.1,Grid.regular _ _ hx.2.2⟩
  · exact fun _ hx => Grid.proj_lift S.axes b hx.2.1 hx.2.2

end SharpPeriods.Horizontal.System