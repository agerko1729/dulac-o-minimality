module

public import SharpLN.CompactPatches
import all SharpLN.CompactPatches
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# Missing frontiers for arbitrary coordinate projections (§7.3)

Permute the compact approximants after the cut. This keeps
the blocks and their independent coordinates in their original
order when testing the support.
-/

namespace SharpLN.Presentation

open LN Filtration Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n m k F D d : ℕ} {R : Blocks} {E : ℕ → ℕ}

theorem differentiable_project (e : Fin m ↪ Fin n) : Differentiable ℝ (project e) := by
  apply differentiable_pi.mpr
  intro i
  exact differentiable_apply (e i)

/-- For a patch of source dimension at most the base arity,
the missing frontier has null projection to any such base. -/
theorem SourceEstimate.patch_gap_null (h : SourceEstimate R E) {K : Compact n}
    (hs : sources R n (K : Set (RealSpace n)) F D) {f : RealSpace n → ℝ}
    (hf : LevelCosts f d) (e : Fin m ↪ Fin n) (hd : dimH (patch K f) ≤ m) :
    volume (project e '' (patchGap K f hf.continuous : Set (RealSpace n))) = 0 := by
  have hn : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  obtain ⟨k,rfl⟩ : ∃ k, n = k+m := ⟨n-m,by omega⟩
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_extending_pair (firstIndex k m) e
    (firstIndex k m).injective e.injective
  let u := g.toEmbedding
  let p := approx K f hf.continuous
  let S := patchGap K f hf.continuous
  have he : project (firstIndex k m) ∘ project u = project e := by
    ext x i
    exact congrArg x (hg i)
  have hi : Function.Injective (project u) := by
    intro x y hh
    funext j
    obtain ⟨i,rfl⟩ := g.surjective j
    exact congrFun hh i
  obtain ⟨a,b,hb⟩ := compact_box (projectSet u K)
  have ht : Tendsto (fun i => projectSet u (p i)) atTop (𝓝 (projectSet u (patchClosure K f))) :=
    ((continuous_projectSet u).tendsto _).comp approx_limit
  rw [← he, image_comp]
  refine h.missing_projection ht (fun _ _ hh => image_mono (approx_mono hh))
    (fun i => (image_mono ((approx_sub i).trans inter_subset_left)).trans hb)
    (fun i => family_projection (approx_family h hs hf i) u)
    (fun i => (differentiable_project u).differentiableOn.dimH_image_le.trans
      ((dimH_mono (approx_sub i)).trans hd))
    (S.isCompact.image (continuous_project u)) (image_mono inter_subset_left) ?_
  intro i
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,hy,rfl⟩ ⟨z,hz,heq⟩
  rw [hi heq] at hz
  rw [patchGap_eq] at hy
  exact hy.2 (approx_sub i hz)

end

end SharpLN.Presentation
