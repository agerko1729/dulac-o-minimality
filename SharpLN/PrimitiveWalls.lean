module

public import SharpLN.PersistentStrips
public import SharpLN.CompactSources

@[expose] public section

/-!
# Primitive boundary walls and their limits (§8.1)

The source input consists of compact null wall and
exception sets for primitive presentations. The wall
projection is locally open away from the exceptions.
We take limits in the two target spaces, so the
dimensions of the source presentations need not agree.
-/

namespace SharpLN.Presentation

open LN Set TopologicalSpace MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {n F D G c : ℕ} {R : Blocks} {E : ℕ → ℕ}
variable {K : Compact (n+1)} {S : Set (RealSpace (n+1))}

/-- Data for a boundary estimate in an open target domain. -/
structure WallPair (R : Blocks) (S : Set (RealSpace (n+1))) (K W : Compact (n+1))
    (Z : Compact n) (F D : ℕ) : Prop where
  covers : S ∩ rim univ K ⊆ W
  boundW : (W : Set (RealSpace (n+1))) ⊆ Icc 0 1
  boundZ : (Z : Set (RealSpace n)) ⊆ Icc 0 1
  costW : W ∈ family (sources R) (n+1) F D
  costZ : Z ∈ family (sources R) n F D
  nullW : volume (W : Set (RealSpace (n+1))) = 0
  nullZ : volume (Z : Set (RealSpace n)) = 0

/-- The two target-space bounds survive the compact limit.
The approximating wall and exception sets can be retained
for the separate persistence argument. -/
theorem SourceEstimate.wall_limit (h : SourceEstimate R E) (ho : IsOpen S)
    (hK : K ∈ family (sources R) (n+1) F D)
    (hs : ∀ L ∈ primitive (sources R) (n+1) F D,
      ∃ W Z, WallPair R S L W Z G c ∧ Persistent W Z) :
    ∃ W Z, WallPair R S K W Z G c ∧
      ∃ (p : ℕ → Compact (n+1)) (q : ℕ → Compact n),
        Tendsto p atTop (𝓝 W) ∧ Tendsto q atTop (𝓝 Z) ∧ ∀ i, Persistent (p i) (q i) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hK
  choose w z hw hz using fun i => hs (u i) (hu i)
  let T := {K : Compact (n+1) | (K : Set (RealSpace (n+1))) ⊆ Icc 0 1}
  let V := {K : Compact n | (K : Set (RealSpace n)) ⊆ Icc 0 1}
  have hc : IsCompact (T ×ˢ V) := (Compacts.isCompact_subsets_of_isCompact isCompact_Icc).prod
    (Compacts.isCompact_subsets_of_isCompact isCompact_Icc)
  obtain ⟨⟨W,Z⟩,⟨hW,hZ⟩,j,hj,hj'⟩ := hc.tendsto_subseq (x := fun i => (w i,z i))
    (fun i => ⟨(hw i).boundW,(hw i).boundZ⟩)
  let p i := w (j i)
  let q i := z (j i)
  have hp : Tendsto p atTop (𝓝 W) := (continuous_fst.tendsto _).comp hj'
  have hq : Tendsto q atTop (𝓝 Z) := (continuous_snd.tendsto _).comp hj'
  have hcost i := (hw (j i)).costW
  have hbase i := (hw (j i)).costZ
  have he : S ∩ rim univ K ⊆ W := by
    refine boundary_limit (ht.comp hj.tendsto_atTop) hp convex_univ
      (Eventually.of_forall fun _ => subset_univ _) ?_
    intro x hx
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho _ hx
    exact ⟨r,hr,Eventually.of_forall fun i y hy => (hw (j i)).covers ⟨hr' hy.1,hy.2⟩⟩
  exact ⟨W,Z,⟨he,hW,hZ,family_closed.mem_of_tendsto hp (Eventually.of_forall hcost),
    family_closed.mem_of_tendsto hq (Eventually.of_forall hbase),
    h.null_limit hp (fun i => (hw (j i)).boundW) hcost (fun i => (hw (j i)).nullW),
    h.null_limit hq (fun i => (hw (j i)).boundZ) hbase (fun i => (hw (j i)).nullZ)⟩,
    p,q,hp,hq,fun i => hz (j i)⟩

end

end SharpLN.Presentation
