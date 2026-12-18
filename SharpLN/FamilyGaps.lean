module

public import SharpLN.CompactPatches
import all SharpLN.CompactPatches

@[expose] public section

/-!
# Missing frontiers inside compact presentations (§§7.3–8.1)

The compact support may itself be a limit. Cutting it
at successively smaller positive levels still gives a
uniformly controlled exhaustion. Nullity of each
one-coordinate augmentation of the base suffices for
nullity of the projected missing frontier.
-/

namespace SharpLN.Presentation

open LN Filtration Set MeasureTheory Filter

set_option autoImplicit false

noncomputable section

variable {n m k F D d : ℕ} {R : Blocks} {E : ℕ → ℕ} {K : Compact n}
variable {f : RealSpace n → ℝ}

def levelDegree (E : ℕ → ℕ) (F D d : ℕ) := (D+d+2)^(E F+2)

theorem SourceEstimate.family_lower (h : SourceEstimate R E)
    (hs : K ∈ family (sources R) n F D) (hf : LevelCosts f d) (a : ℝ) :
    cut f hf.continuous a K ∈ family (sources R) n F (levelDegree E F D d) := by
  let g (x : RealSpace n) := f x - a
  have hg : Continuous g := hf.continuous.sub continuous_const
  have eqn : cut f hf.continuous a K = cut g hg 0 K := by
    apply SetLike.ext
    intro x
    change (x ∈ K ∧ f x ≤ a) ↔ x ∈ K ∧ f x - a ≤ 0
    simp
  have hl (r : ℝ) : Signs {x | g x ≤ r} d := by
    have he : {x | g x ≤ r} = {x | f x ≤ r+a} := by ext; simp [g]
    rw [he]
    exact hf.lower _
  rw [eqn]
  have hh := family_cut hs le_rfl g hg
    (fun r _ => h.cutBounds (isClosed_le hg continuous_const) (hl r))
  exact family_mono le_rfl (cut_degree _ _ _ (Nat.le_add_right _ _)) hh

theorem LevelCosts.neg (hf : LevelCosts f d) : LevelCosts (fun x => - f x) d := by
  refine ⟨hf.continuous.neg,fun r => ?_,fun r => ?_⟩
  · have he : {x | -f x ≤ r} = {x | -r ≤ f x} := by ext; exact neg_le
    rw [he]
    exact hf.upper _
  · have he : {x | r ≤ -f x} = {x | f x ≤ -r} := by ext; exact le_neg
    rw [he]
    exact hf.lower _

private theorem approx_presented (h : SourceEstimate R E)
    (hs : K ∈ family (sources R) n F D) (hf : LevelCosts f d) (i : ℕ) :
    approx K f hf.continuous i ∈ family (sources R) n F (levelDegree E F D d) := by
  have he : approx K f hf.continuous i = cut _ hf.neg.continuous (-(1/(i+1:ℝ))) K := by
    apply SetLike.ext
    intro x
    change (x ∈ K ∧ 1/(i+1:ℝ) ≤ f x) ↔ x ∈ K ∧ - f x ≤ -(1/(i+1:ℝ))
    simp
  rw [he]
  exact h.family_lower hs hf.neg _

theorem SourceEstimate.family_patch (h : SourceEstimate R E)
    (hs : K ∈ family (sources R) n F D) (hf : LevelCosts f d) :
    patchClosure K f ∈ family (sources R) n F (levelDegree E F D d) :=
  family_closed.mem_of_tendsto approx_limit (Eventually.of_forall (approx_presented h hs hf))

theorem SourceEstimate.family_gap (h : SourceEstimate R E)
    (hs : K ∈ family (sources R) n F D) (hf : LevelCosts f d) :
    patchGap K f hf.continuous ∈ family (sources R) n F (levelDegree E F (levelDegree E F D d) d) :=
  h.family_lower (h.family_patch hs hf) hf 0

theorem SourceEstimate.family_gap_null (h : SourceEstimate R E) {K : Compact (k+m)}
    {f : RealSpace (k+m) → ℝ} (hs : K ∈ family (sources R) (k+m) F D) (hf : LevelCosts f d)
    (hz : ∀ j : Fin k, volume (withCoord j m '' patch K f) = 0) :
    volume (project (firstIndex k m) '' (patchGap K f hf.continuous : Set (RealSpace (k+m)))) = 0 := by
  obtain ⟨v,w,hb⟩ := compact_box K
  rw [← firstCoords_eq]
  let c := levelDegree E F D d
  let a := c+(2*(k+m)+2)
  refine Presentation.missing_projection (p := approx K f hf.continuous)
    (M := cutDegree c a ((a+2)^E F)) approx_limit approx_mono
    (fun i => (approx_sub i).trans (inter_subset_left.trans hb)) ?_
    (fun i j => measure_mono_null (image_mono (approx_sub i)) (hz j))
    (patchGap K f hf.continuous).isCompact inter_subset_left ?_
  · intro i x y
    obtain ⟨L,hL,he⟩ := family_box (approx_presented h hs hf i) le_rfl
      (fun a b => h.cutBounds isClosed_Icc (signs_box a b)) x y
    rw [← he]
    exact family_components hL
  · intro i
    rw [patchGap_eq]
    exact Set.disjoint_left.mpr fun _ hx hy => hx.2 (approx_sub i hy)

end

end SharpLN.Presentation
