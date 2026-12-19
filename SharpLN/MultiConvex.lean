module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

/-!
# Constancy on regular values inside a convex region

Translate the joining segment slightly so its entire line
avoids the exceptional set. The local counts near both
endpoints are unchanged.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function
open scoped Topology

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G U : Set E} {f : E → ℕ}

theorem convex_counts (ho : IsOpen U) (hc : Convex ℝ U)
    (hG : ∀ v : E, Dense {p | ∀ t : ℝ, p+t • v ∈ G})
    (h : ∀ p ∈ U, p ∈ G → ∀ᶠ q in 𝓝 p, f q = f p)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hx' : x ∈ G) (hy' : y ∈ G) : f x = f y := by
  let v := y-x
  have hv : x+v=y := by unfold v; abel
  have ht : Tendsto (fun p => p+v) (𝓝 x) (𝓝 y) := by
    rw [← hv]
    exact (continuous_id'.add continuous_const).tendsto x
  have he : ∀ᶠ p in 𝓝 x, (p ∈ U ∧ f p = f x) ∧ (p+v ∈ U ∧ f (p+v) = f y) :=
    (Filter.Eventually.and (ho.mem_nhds hx) (h x hx hx')).and (ht.eventually
      (Filter.Eventually.and (ho.mem_nhds hy) (h y hy hy')))
  obtain ⟨p,⟨⟨hp,hpx⟩,hp',hpy⟩,hgood⟩ := mem_closure_iff_nhds.mp (hG v x) _ he
  let g := fun t : ℝ => p+t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hh : ContinuousOn (f ∘ g) (Icc (0 : ℝ) 1) := by
    intro t ht'
    have h₁ := h (g t) (hc.add_smul_mem hp hp' ht') (hgood t)
    exact (continuousAt_const.congr_of_eventuallyEq ((hg.tendsto t).eventually h₁)).continuousWithinAt
  have hu := (isPreconnected_Icc.image _ hh).subsingleton
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))
  simpa [g,hpx,hpy] using hu

end SharpLN.Annular.Multiplicity
