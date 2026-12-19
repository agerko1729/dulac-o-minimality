module

public import SharpLN.DistanceLevels
public import SharpLN.ChartTubes

@[expose] public section

/-!
# Compact supports for smooth semialgebraic patches

A patch is relatively open in the global zero locus
of its defining equations. Its complement there is
closed, so compactly truncating that complement
furnishes a positive level test for the patch.
-/

namespace SharpLN.Presentation

open LN Set SmoothSA Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m d D G F c : ℕ} {R : Blocks} {W H : Set (RealSpace m)}

def zeroLocus (T : SmoothSA.Patch m G) := {x | equations T.polys x = 0}

theorem zeroLocus_cost (T : SmoothSA.Patch m G) : Signs (zeroLocus T) (T.r+G) := by
  have h : BExprs G (equations T.polys) := fun i => ⟨T.polys i,T.degree i,fun _ => rfl⟩
  unfold Signs zeroLocus
  simpa only [Fintype.card_fin] using h.zero

theorem zeroLocus_closed (T : SmoothSA.Patch m G) : IsClosed (zeroLocus T) :=
  isClosed_eq (smooth_equations T.polys).continuous continuous_const

theorem offPatch_closed (T : SmoothSA.Patch m G) : IsClosed (zeroLocus T \ T.source) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  by_cases h : z ∈ zeroLocus T
  · have hz' : z ∈ T.source := Classical.byContradiction (fun hn => hz ⟨h,hn⟩)
    filter_upwards [T.local_eq z hz'] with x hx hi
    exact hi.2 (hx hi.1)
  · filter_upwards [(zeroLocus_closed T).isOpen_compl.mem_nhds h] with x hx hi
    exact hx hi.1

/-- Restrict a compact graph source to any smooth patch
of its ambient polynomial support. -/
theorem patch_support (K L : Compact m) (hK : sources R m (K : Set (RealSpace m)) F D)
    (hL : Signs (L : Set (RealSpace m)) D) (he : (K : Set (RealSpace m)) = (L : Set (RealSpace m)) ∩ H)
    (T : SmoothSA.Patch m G) (hT : T.source ⊆ L)
    (h₁ : D+(m+G) ≤ c) (h₂ : distanceCost m (D+(m+G)+G) ≤ c) :
    ∃ (S : Compact m) (f : RealSpace m → ℝ), sources R m (S : Set (RealSpace m)) F c ∧
      LevelCosts f c ∧ patch S f = T.source ∩ H := by
  rcases T.source.eq_empty_or_nonempty with ht | ⟨x,hx⟩
  · refine ⟨K,fun _ => 0,sources_mono hK le_rfl (by omega),⟨continuous_const,?_,?_⟩,?_⟩
    · exact fun _ => ⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩
    · exact fun _ => ⟨∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩
    · ext; simp [patch,ht]
  have hr : T.r ≤ m := by have := T.dim hx; omega
  let Z := zeroLocus T
  let A := (L : Set (RealSpace m)) ∩ (Z \ T.source)
  let S : Compact m := ⟨(K : Set (RealSpace m)) ∩ Z,K.isCompact.inter_right (zeroLocus_closed T)⟩
  have hc : IsCompact A := L.isCompact.inter_right (offPatch_closed T)
  have hZ : Signs Z (m+G) := (zeroLocus_cost T).mono (by omega)
  have hA : Signs A (D+(m+G)+G) := by
    have h' : Signs T.source G := T.cost
    exact (hL.inter (hZ.inter h'.compl)).mono (by omega)
  obtain ⟨f,hf,hf'⟩ := exclude_compact hc hA
  have hs : sources R m (S : Set (RealSpace m)) F c :=
    sources_mono (sources_cut hK (zeroLocus_closed T) hZ) le_rfl h₁
  refine ⟨S,f,hs,hf.mono h₂,?_⟩
  ext z
  change (z ∈ (K : Set (RealSpace m)) ∧ z ∈ Z) ∧ 0 < f z ↔ z ∈ T.source ∧ z ∈ H
  rw [he,hf']
  exact ⟨fun ⟨⟨⟨hL,hH⟩,hZ⟩,hn⟩ => ⟨Classical.byContradiction (fun h => hn ⟨hL,hZ,h⟩),hH⟩,
    fun ⟨ht,hH⟩ => ⟨⟨⟨hT ht,hH⟩,T.zero _ ht⟩,fun h => h.2.2 ht⟩⟩

end

end SharpLN.Presentation
