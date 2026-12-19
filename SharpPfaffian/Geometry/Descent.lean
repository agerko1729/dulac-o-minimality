module

public import SharpPfaffian.Geometry.Crossing
public import SharpLN.ExpCrossingBounds

@[expose] public section

/-!
# Removing one triangular equation

Choose a lexicographic extremum in each prescribed compact component.
Every patch through such an extremum has zero tangent kernel for this
prefix. Dropping the last equation gives either a discrete locus or
a transverse curve, even when none of the solutions is definable.
-/

namespace SharpLN.Triangular

open LN Presentation Set Filter Function Module
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m j : ℕ} {W : Set (RealSpace m)} {P : Model W}

namespace Patch

variable (T : Patch P)

def hits (j : ℕ) := {x ∈ T.carrier j | P.plane T.plane j x = ⊥}

theorem extremum (hj : j ≤ m) {S : Set (RealSpace m)} (hsub : T.carrier j ⊆ S)
    {p x : RealSpace m} (hx : x ∈ T.carrier j) (hc : x ∈ connectedComponentIn S p)
    (hm : ∀ y ∈ connectedComponentIn S p, ¬ Improves x y) : x ∈ T.hits j := by
  refine ⟨hx,bot_unique fun v hv => ?_⟩
  change v = 0
  by_contra hn
  obtain ⟨k,⟨c⟩⟩ := T.sheets hj hx
  let e : Fin 0 ↪ Fin m := Fin.castLEEmb (Nat.zero_le m)
  have he : linearProject e v = 0 := Subsingleton.elim _ _
  obtain ⟨C,_,hC,hs,ht,y,hy,_,hi⟩ := c.lex (linearProject e)
    (fun y hy => (CoordinateRanks.image (T.labels j hj _ hy.1 _ hx.1) e).le)
    (fun i h y hy => CoordinateRanks.vanish (T.labels j hj _ hx.1 _ hy.1) e i h)
    ⟨v,hv,he,hn⟩ univ_mem
  have hCS : C ⊆ connectedComponentIn S p := by
    rw [connectedComponentIn_eq hc]
    exact ht.isPreconnected.subset_connectedComponentIn hC (hs.trans (inter_subset_left.trans hsub))
  exact hm y (hCS hy) hi

theorem hits_count (a : Fin m) :
    (T.hits (a.val+1)).encard ≤ ENat.card (ConnectedComponents (T.carrier a.val)) := by
  classical
  let j := a.val
  let S := T.carrier j
  let t := P.plane T.plane j
  let Z := T.hits (j+1)
  change Z.encard ≤ ENat.card (ConnectedComponents S)
  rcases Z.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have hl (x) (hx : x ∈ T.source) : P.plane T.plane (j+1) x = ⊥ := by
    have he := CoordinateRanks.dimension (T.labels (j+1) a.isLt x hx z hz.1.1)
    rw [hz.2,finrank_bot] at he
    exact Submodule.finrank_eq_zero.mp he
  have hn (x) (hx : x ∈ S) (v) (hv : v ∈ t x) (hv' : P.row a x v = 0) : v = 0 := by
    have hh : v ∈ P.plane T.plane (a.val+1) x := by
      rw [P.plane_succ]; exact ⟨hv,hv'⟩
    rw [hl x hx.1] at hh
    exact hh
  have hT := transverse_sheets (S := S) (t := t) (fun _ hx => T.sheets (Nat.le_of_lt a.isLt) hx)
    (fun x hx y hy => T.labels j a.isLt.le x hx.1 y hy.1) hn
  have hs (x : Z) : x.val ∈ S ∧ P.f x.val a = 0 := by
    obtain ⟨hx,hx'⟩ := x.prop.1
    rw [P.locus_succ] at hx'
    exact ⟨⟨hx,hx'.1⟩,hx'.2⟩
  let inc (x : Z) : S := ⟨x.val,(hs x).1⟩
  have hi : Injective (ConnectedComponents.mk ∘ inc) := by
    intro x y he
    have hc : inc y ∈ connectedComponent (inc x) := ConnectedComponents.coe_eq_coe'.mp he.symm
    suffices hh : inc x = inc y from Subtype.ext (congrArg (fun z : S => z.val) hh)
    rcases hT with ht | ⟨i,ht⟩
    · let _ := ht
      rw [connectedComponent_eq_singleton,mem_singleton_iff] at hc
      exact hc.symm
    · refine ht.unique (f := fun z => P.f z a) ?_ ?_ ?_ hn hc (hs x).2 (hs y).2
      · exact fun z hz => (contDiffAt_pi.mp (P.smooth _ (T.subset hz.1)) a).differentiableAt one_ne_zero
      · exact fun z hz => P.continuous a z (T.subset hz.1)
      · intro z hz hf
        apply P.row_exact a (T.subset hz.1)
        rw [P.locus_succ]
        exact ⟨hz.2,hf⟩
  exact ENat.card_le_card_of_injective hi

end Patch

theorem prefix_step (P : Model W) (a : Fin m) {A : Set (RealSpace m)} (hA : IsCompact A)
    (s : Finset (Patch P)) (hcov : A = ⋃ T ∈ s, T.source) :
    ENat.card (ConnectedComponents ↥(A ∩ P.locus (a.val+1))) ≤
      ∑ T ∈ s, ENat.card (ConnectedComponents (T.carrier a.val)) := by
  let j := a.val+1
  let S := A ∩ P.locus j
  have hW : A ⊆ W := hcov ▸ iUnion₂_subset fun T _ => T.subset
  have hk : IsCompact S := P.compact j hA hW
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hk
  calc
    _ ≤ (⋃ T ∈ s, T.hits j).encard := ExpCrossing.component_bound_of_hits (by
      intro p hp
      have hK : IsCompact (connectedComponentIn S p) := by
        rw [connectedComponentIn_eq_image hp]
        exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
      obtain ⟨z,hz,hm⟩ := lex_extremum hK ⟨p,mem_connectedComponentIn hp⟩
      have hs := connectedComponentIn_subset _ _ hz
      obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp (hcov ▸ hs.1)
      have hsub : T.source ⊆ A := hcov.symm ▸ subset_iUnion₂_of_subset T hT subset_rfl
      exact ⟨z,hz,mem_iUnion₂_of_mem hT (T.extremum a.isLt
        (inter_subset_inter_left _ hsub) ⟨ht,hs.2⟩ hz hm)⟩)
    _ ≤ ∑ T ∈ s, (T.hits j).encard := Finset.set_encard_biUnion_le s _
    _ ≤ _ := Finset.sum_le_sum fun T _ => T.hits_count a

end
end SharpLN.Triangular
