module

public import SharpLN.SmoothPredicates
import SharpLN.PolyLevels
import Mathlib.Topology.Order.LeftRightNhds

@[expose] public section

/-!
# One-sided semialgebraic germs

If a one-dimensional sign condition holds arbitrarily
close to a point on the right, it holds on a whole
interval to the right. This follows from the finiteness
of the connected components.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent
open scoped Topology

noncomputable section

set_option autoImplicit false

theorem SA.components {m : ℕ} {p : Space m → Prop} (hp : SA p) : Finite (ConnectedComponents {x | p x}) := by
  obtain ⟨d,hd⟩ := hp
  have h := SignBudget.polynomial_bound (Homeomorph.refl _) hd
  rcases finite_or_infinite (ConnectedComponents {x | p x}) with hf | hi
  · exact hf
  · rw [ENat.card_eq_top_of_infinite] at h
    exact (ENat.natCast_ne_top _ (top_unique h)).elim

theorem SA.right_germ {p : Space 1 → Prop} (hp : SA p) {a : ℝ}
    (h : ∃ᶠ t in 𝓝[>] a, p (fun _ => t)) : ∀ᶠ t in 𝓝[>] a, p (fun _ => t) := by
  let X := {x | p x}
  let C := ConnectedComponents X
  have : Finite C := hp.components
  let f (x : X) := x.val 0
  have hf : Continuous f := (continuous_apply 0).comp continuous_subtype_val
  have hC : ∃ᶠ t in 𝓝[>] a, ∃ i : C, ∃ x : X, ConnectedComponents.mk x = i ∧ f x = t := by
    refine h.mono fun t ht => ?_
    let x : X := ⟨fun _ => t,ht⟩
    exact ⟨_,x,rfl,rfl⟩
  obtain ⟨i,hi⟩ := frequently_exists.mp hC
  obtain ⟨b,⟨y,hy,hy'⟩,hb⟩ := (hi.and_eventually self_mem_nhdsWithin).exists
  let U := f '' connectedComponent y
  have ho : OrdConnected U := (isPreconnected_connectedComponent.image _ hf.continuousOn).ordConnected
  have hbu : b ∈ U := ⟨y,mem_connectedComponent,hy'⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  obtain ⟨v,⟨z,hz,hz'⟩,hv⟩ := (hi.and_eventually (Ioo_mem_nhdsGT ht.1)).exists
  have hvu : v ∈ U := ⟨z,ConnectedComponents.coe_eq_coe'.mp (hz.trans hy.symm),hz'⟩
  obtain ⟨w,_,hw⟩ := ho.out hvu hbu ⟨hv.2.le,ht.2.le⟩
  have he : w.val = fun _ => t := by
    funext i
    rw [Subsingleton.elim i 0]
    exact hw
  exact he ▸ w.prop

end
end SharpLN.SmoothSA
