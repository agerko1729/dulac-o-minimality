module

public import SharpLN.CurveGerm
public import SharpLN.LateralEscape

@[expose] public section

/-!
# Openness at almost every modulus

The one-variable open mapping theorem along a curve germ gives
a dichotomy. Local constancy can obstruct openness only at
countably many moduli, by separability of the source curve.
-/

namespace SharpLN.Annular.Curve

open Set Function Filter Ray MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : V ι → V ι} {i : ι} {f g : V ι → ℂ} {C : Set (V ι)}

theorem constant_or_open (hC : C ⊆ locus F i) (x : C)
    (hs : ∀ᶠ y in 𝓝 x.val, y ∈ locus F i → y ∈ C)
    (hF : ContDiffAt ℂ 1 F x.val) (hf : ContDiffAt ℂ 1 f x.val)
    (hp : Pivot F i f x.val) (hg : ContDiffAt ℂ 1 g x.val) :
    (∀ᶠ y in 𝓝 x, g y.val = g x.val) ∨ ∀ W ∈ 𝓝 x, (g ∘ Subtype.val) '' W ∈ 𝓝 (g x.val) := by
  obtain ⟨ψ, hψ, ha, hr, hl⟩ := germ (hC x.property) hF hf hp
  have hc : ContDiffAt ℂ 1 (g ∘ ψ) (f x.val) :=
    (hψ.symm ▸ hg).comp (f x.val) ha.contDiffAt
  have hb : AnalyticAt ℂ (g ∘ ψ) (f x.val) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((hc.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero)
  have hh := hb.eventually_constant_or_nhds_le_map_nhds
  simp only [Function.comp_apply, hψ] at hh
  rcases hh with h | h
  · left
    have he : ∀ᶠ y in 𝓝 x.val, y ∈ locus F i → g y = g x.val := by
      filter_upwards [hl, hf.continuousAt.eventually h] with y hy hm hy'
      rwa [hy hy'] at hm
    filter_upwards [continuous_subtype_val.continuousAt.eventually he] with y hy
    exact hy (hC y.property)
  · right
    intro W hW
    obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype C x W).mp hW
    apply h
    change ∀ᶠ t in 𝓝 (f x.val), g (ψ t) ∈ (g ∘ Subtype.val) '' W
    have ht : Tendsto ψ (𝓝 (f x.val)) (𝓝 x.val) := by
      simpa only [ContinuousAt, hψ] using ha.continuousAt
    filter_upwards [hr, ht.eventually hs, ht.eventually hU] with t hr' hs' ht'
    exact ⟨⟨ψ t, hs' hr'.2⟩, hsub ht', rfl⟩

theorem opens_ae {X : Type*} [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    (g : X → ℂ) (m : X → ℝ) (c : ℝ)
    (h : ∀ x, m x < c → (∀ᶠ y in 𝓝 x, g y = g x) ∨ ∀ W ∈ 𝓝 x, g '' W ∈ 𝓝 (g x)) :
    ∀ᵐ r : ℝ, LateralEscape.Opens g m c r := by
  let S (r : ℝ) := {x | ‖g x‖ = r}
  let A := {r | (interior (S r)).Nonempty}
  have hp : A.PairwiseDisjoint S := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x ha hb => hab (ha.symm.trans hb)
  have hc : A.Countable := hp.countable_of_nonempty_interior (fun _ h' => h')
  filter_upwards [hc.ae_notMem volume] with r hr x hx he
  rcases h x hx with h' | h'
  · exact (hr ⟨x, mem_interior_iff_mem_nhds.mpr
      (h'.mono fun y hy => (congrArg norm hy).trans he)⟩).elim
  · exact h'

end

end SharpLN.Annular.Curve
