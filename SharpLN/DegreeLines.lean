module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

/-!
# Constancy of signed counts through regular faces

Values are compared only on a dense set. The remaining exceptional
images have codimension at least two. A dense family of parallel lines
avoids them, so constancy propagates from an empty half-space.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Module Filter
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem dense_lines (p : E →L[ℝ] F) (hp : Function.Surjective p) (v : E) (hv : p v = 0)
    {B : Set E} (hB : dimH B < finrank ℝ F) :
    Dense {x : E | ∀ t : ℝ, x + t • v ∉ B} := by
  have hd := dense_compl_of_dimH_lt_finrank ((p.lipschitzWith.dimH_image_le B).trans_lt hB)
  apply (hd.preimage (p.isOpenMap hp)).mono
  intro x hx t ht
  exact hx ⟨x + t • v, ht, by simp [hv]⟩

theorem avoid (l : E →L[ℝ] ℝ) (v : E) (hv : l v = 1) {B : Set E}
    (hB : dimH B < (finrank ℝ E - 1 : ℕ)) : Dense {x : E | ∀ t : ℝ, x + t • v ∉ B} := by
  let p := ContinuousLinearMap.id ℝ E - l.smulRight v
  have hk (x : E) : p x ∈ l.ker := by
    change l (x - l x • v) = 0
    simp [hv]
  let q := p.codRestrict l.ker hk
  have hq : Function.Surjective q := by
    intro x
    refine ⟨x, Subtype.ext ?_⟩
    change x.val - l x.val • v = x.val
    rw [show l x.val = 0 from x.prop, zero_smul, sub_zero]
  have hv' : q v = 0 := Subtype.ext (by change v - l v • v = 0; simp [hv])
  refine dense_lines q hq v hv' (hB.trans_le (Nat.cast_le.mpr ?_))
  have h₁ := l.toLinearMap.finrank_range_add_finrank_ker
  have h₂ : finrank ℝ l.range ≤ 1 := by simpa using Submodule.finrank_le l.range
  omega

omit [FiniteDimensional ℝ E] in
theorem propagation {G B : Set E} {Y : Type*} {f : E → Y} {z : Y} (hg : Dense G)
    (h : ∀ x ∉ B, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ G, ∀ w ∈ U ∩ G, f y = f w)
    {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1) (hd : Dense {x : E | ∀ t : ℝ, x + t • v ∉ B})
    (a : ℝ) (hz : ∀ x ∈ G, l x < a → f x = z) : Dense {x | x ∈ G ∧ f x = z} := by
  let C := {x | x ∈ G ∧ f x = z}
  have hop (x) (hx : x ∈ closure C) (hb : x ∉ B) : closure C ∈ 𝓝 x := by
    obtain ⟨U,hU,hh⟩ := h x hb
    obtain ⟨y,hy,hy',he⟩ := mem_closure_iff_nhds.mp hx U hU
    have hsub : interior U ∩ G ⊆ C := by
      intro z hz
      exact ⟨hz.2,(hh _ ⟨interior_subset hz.1,hz.2⟩ y ⟨hy,hy'⟩).trans he⟩
    exact mem_of_superset (interior_mem_nhds.mpr hU)
      ((hg.open_subset_closure_inter isOpen_interior).trans (closure_mono hsub))
  have hlow : {x | l x < a} ⊆ closure C :=
    (hg.open_subset_closure_inter (isOpen_lt l.continuous continuous_const)).trans
      (closure_mono (fun x hx => ⟨hx.2,hz x hx.2 hx.1⟩))
  have hline : {x : E | ∀ t : ℝ, x + t • v ∉ B} ⊆ closure C := by
    intro x hx
    let u := fun t : ℝ => x + t • v
    have hu : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
    have hc : IsClopen (u ⁻¹' closure C) :=
      ⟨isClosed_closure.preimage hu,isOpen_iff_mem_nhds.mpr fun t ht => hu.continuousAt (hop _ ht (hx t))⟩
    have he : (u ⁻¹' closure C).Nonempty := by
      refine ⟨a-l x-1,hlow ?_⟩
      change l (x + (a-l x-1) • v) < a
      rw [map_add, map_smul, hv, smul_eq_mul, mul_one]
      linarith
    have h₀ : (0 : ℝ) ∈ u ⁻¹' closure C := by rw [hc.eq_univ he]; exact mem_univ _
    simpa [u] using h₀
  exact fun x => closure_minimal hline isClosed_closure (hd x)

theorem signed_zero {G B : Set E} {Y : Type*} [Zero Y] {f : E → Y}
    (hg : Dense G) (hb : dimH B < (finrank ℝ E - 1 : ℕ))
    (h : ∀ x ∉ B, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ G, ∀ w ∈ U ∩ G, f y = f w)
    {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1)
    (a : ℝ) (hz : ∀ x ∈ G, l x < a → f x = 0) : Dense {x | x ∈ G ∧ f x = 0} :=
  propagation hg h hv (avoid l v hv hb) a hz

end

end SharpLN.FiberDescent.Degree
