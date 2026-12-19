module

public import SharpLN.CoverIndices
public import SharpLN.OpenBlocks

@[expose] public section

/-!
# Transfer from the open cube to unrestricted coordinates (§9.1)

Compression is a homeomorphism onto the open box
and commutes with base projection. The two compact
tests of each base become table leaves.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Filtration Set Arity

set_option autoImplicit false

noncomputable section

variable {n f b : ℕ} {R : Blocks} {B : Set (RealSpace n)} {V : Set (RealSpace (n+1))}

theorem Piece.table (h : Piece R b f B) :
    table compress (sources R) n (mapped compress ⁻¹' B) f (2*(b^f+1)) := by
  have hn : n ≤ f := le_trans (by omega) h.room
  rw [h.difference,preimage_sdiff]
  exact table_diff (table_leaf hn h.outer_cost.budget) (table_leaf hn h.gap_cost.budget)

private theorem project_pull (hv : V ⊆ openBox (n+1)) :
    Fin.init '' (mapped compress ⁻¹' V) = mapped compress ⁻¹' (Fin.init '' V) := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨mapped compress z,hz,rfl⟩
  · rintro ⟨z,hz,he⟩
    rw [openBox_range] at hv
    obtain ⟨y,hy⟩ := hv hz
    refine ⟨y,show mapped compress y ∈ V from hy.symm ▸ hz,?_⟩
    exact (mapped_embedding n).injective ((congrArg Fin.init hy).trans he)

theorem Cover.table {X : Finset (Compact (n+1))}
    (P : Cover R b f X (openBox (n+1))) (H : ℕ → ℕ) (hb : 2 ≤ b) :
    ∃ m ≤ b^grow H f, Nonempty (TableCover (sources R) compress X m (grow H f) (b^grow H f)) := by
  let V i := mapped compress ⁻¹' P.part i
  have hcov (x : RealSpace (n+1)) : ∃ i, x ∈ V i := P.covers _ (fun _ => compress_mem _)
  have hpart (i) : IsPreconnected (V i) := by
    apply (mapped_embedding (n+1)).isInducing.isPreconnected_image.mp
    have hs : P.part i ⊆ range (mapped compress) := by rw [← openBox_range]; exact (P.piece i).inside
    rw [show mapped compress '' V i = P.part i from image_preimage_eq_of_subset hs]
    exact (P.piece i).connected.2
  have hg := grow_le H f
  have he := expand_linear H hb f
  have hbase (i) : Presentation.table compress (sources R) n (Fin.init '' V i) (grow H f) (b^grow H f) := by
    rw [show Fin.init '' V i = _ from project_pull (P.piece i).inside]
    exact table_mono (Piece.table (P.base i)) hg (by omega)
  refine ⟨P.m,P.count.trans (power_le hb hg),⟨⟨V,hcov,hpart,?_,hbase⟩⟩⟩
  exact fun i _ hK _ hx _ hy => P.same i hK hx hy

end

end SharpLN.Presentation.CompactInduction
