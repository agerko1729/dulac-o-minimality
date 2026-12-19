module

public import SharpLN.OrderedWalls
public import SharpLN.Compress
public import SharpLN.TableProjection

@[expose] public section

/-!
# Compatible compact covers from ordered sections (§8.2)

This assembles a cover in unrestricted real coordinates from
ordered sections over separately presented bases. The open strip
is precisely the image of the corresponding full real cylinder.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n w b F D : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {s : Finset (Compact (n+1))}

theorem mapped_strip (B : Set (RealSpace n)) :
    stripOver (mapped compress '' B) = mapped compress '' (Fin.init ⁻¹' B) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, he⟩, ht⟩
    rw [← compress_range] at ht
    obtain ⟨t, ht⟩ := ht
    refine ⟨Fin.snoc x t, by simpa using hx, ?_⟩
    refine funext (Fin.lastCases ?_ (fun i => ?_))
    · simpa [mapped] using ht
    · simpa [mapped, Fin.init] using congrFun he i
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨Fin.init x, hx, rfl⟩, compress_mem _⟩

private theorem pull_preconnected {V : Set (RealSpace (n+1))}
    (hv : IsPreconnected V) (hs : V ⊆ stripOver (mapped compress '' B)) :
    IsPreconnected (mapped compress ⁻¹' V) := by
  apply (mapped_embedding (n+1)).isInducing.isPreconnected_image.mp
  rw [image_preimage_eq_of_subset]
  · exact hv
  · rw [mapped_strip] at hs
    exact hs.trans (image_subset_range _ _)

private theorem pull_projection {V : Set (RealSpace (n+1))}
    (hs : V ⊆ stripOver (mapped compress '' B)) (he : Fin.init '' V = mapped compress '' B) :
    Fin.init '' (mapped compress ⁻¹' V) = B := by
  rw [mapped_strip] at hs
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, he⟩ := hs hy
    exact (mapped_embedding _).injective he ▸ hz
  · intro hx
    have h : mapped compress x ∈ Fin.init '' V := he.symm ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, he⟩ := h
    obtain ⟨z, hz, rfl⟩ := hs hy
    exact ⟨z, hy, (mapped_embedding n).injective he⟩

/-- Assemble all bases at once. The tests need not themselves
belong to the definable language. Only the base costs enter
the presentation bound for projection. -/
theorem wall_cover (B : Fin b → Set (RealSpace n)) (hB : ∀ i, IsConnected (B i))
    (hc : ∀ x, ∃ i, x ∈ B i) (ht : ∀ i, table compress A n (B i) F D)
    (H : ∀ i, OrderedWalls (mapped compress '' B i) s w) :
    Nonempty (TableCover A compress s (b*(w+w*w)) F D) := by
  classical
  let I := Fin b × OrderedWalls.Index w
  have hi : Fintype.card I = b*(w+w*w) := by simp [I, OrderedWalls.Index]
  rw [← hi]
  let e := (Fintype.equivFin I).symm
  let V (i : I) := (H i.1).part i.2
  let p (i : I) := mapped compress ⁻¹' V i
  have hs (i : I) : V i ⊆ stripOver (mapped compress '' B i.1) := (H i.1).sub i.2
  have hk (i) : IsConnected (mapped compress '' B i) :=
    (hB i).image _ (mapped_embedding n).continuous.continuousOn
  have hcov (x : RealSpace (n+1)) : ∃ i : I, x ∈ p i := by
    obtain ⟨i, hi⟩ := hc (Fin.init x)
    have hh : mapped compress x ∈ stripOver (mapped compress '' B i) := by
      rw [mapped_strip]
      exact mem_image_of_mem _ hi
    obtain ⟨j, hj⟩ := (H i).covers hh
    exact ⟨(i,j), hj⟩
  have hbase (i : I) : table compress A n (Fin.init '' p i) F D := by
    rcases (H i.1).projection i.2 with h | h
    · have he : Fin.init '' p i = B i.1 := pull_projection (hs i) h
      rw [he]
      exact ht _
    · have he : p i = ∅ := by simp [p, V, h]
      rw [he, image_empty]
      exact ⟨(ht i.1).1, ∅, by simp, by simp, by simp⟩
  refine ⟨⟨fun i => p (e i), ?_, ?_, ?_, fun i => hbase (e i)⟩⟩
  · intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨e.symm i, by simpa using hi⟩
  · intro i
    exact pull_preconnected ((H (e i).1).preconnected (hk _) (e i).2) (hs (e i))
  · intro i K hK x hx y hy
    have hb : mapped compress '' B (e i).1 ⊆ Icc 0 1 :=
      image_subset_iff.mpr (fun _ _ => mapped_box _)
    rcases (H (e i).1).compatible (hk _) hb (e i).2 hK with h | h
    · exact iff_of_true (h hx) (h hy)
    · exact iff_of_false (Set.disjoint_left.mp h hx) (Set.disjoint_left.mp h hy)

end

end SharpLN.Presentation
