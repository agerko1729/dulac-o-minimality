module

public import SharpLN.PrimitiveWalls

@[expose] public section

/-!
# Finite unions of null boundary walls (§8.1)

Persistence of every summand suffices away from the
union of the base exceptions. Wall and exception
degrees increase additively.
-/

namespace SharpLN.Presentation

open LN Set MeasureTheory

set_option autoImplicit false

noncomputable section

variable {n F D G d : ℕ} {R : Blocks} {A B : Set (RealSpace (n+1))}

structure WallEnvelope (R : Blocks) (A : Set (RealSpace (n+1))) (F D : ℕ) where
  W : Compact (n+1)
  Z : Compact n
  covers : A ⊆ W
  boundW : (W : Set (RealSpace (n+1))) ⊆ Icc 0 1
  boundZ : (Z : Set (RealSpace n)) ⊆ Icc 0 1
  costW : W ∈ family (sources R) (n+1) F D
  costZ : Z ∈ family (sources R) n F D
  nullW : volume (W : Set (RealSpace (n+1))) = 0
  nullZ : volume (Z : Set (RealSpace n)) = 0
  persist : Persistent W Z

private theorem stripBase_sup (X Y : Compact (n+1)) (V : Set ℝ) :
    stripBase (X ⊔ Y) V = stripBase X V ∪ stripBase Y V := by
  unfold stripBase
  change Fin.init '' (((X : Set (RealSpace (n+1))) ∪ Y) ∩ _) = _
  rw [union_inter_distrib_right,image_union]

theorem Persistent.sup {X Y : Compact (n+1)} {U V : Compact n}
    (h : Persistent X U) (g : Persistent Y V) : Persistent (X ⊔ Y) (U ⊔ V) := by
  intro S hs
  rw [stripBase_sup]
  rintro x ⟨hx,hz⟩
  rcases hx with hx | hx
  · exact interior_mono subset_union_left (h _ hs ⟨hx,fun hu => hz (.inl hu)⟩)
  · exact interior_mono subset_union_right (g _ hs ⟨hx,fun hv => hz (.inr hv)⟩)

namespace WallEnvelope

def empty (hn : n+1 ≤ F) : WallEnvelope R (∅ : Set (RealSpace (n+1))) F 1 :=
  ⟨⊥,⊥,empty_subset _,empty_subset _,empty_subset _,
    subset_closure (primitive_empty hn (by omega)),subset_closure (primitive_empty (by omega) (by omega)),
    measure_empty,measure_empty,fun _ _ _ ⟨⟨_,⟨hx,_⟩,_⟩,_⟩ => hx.elim⟩

def mono (X : WallEnvelope R A F D) (hs : B ⊆ A) (hf : F ≤ G) (hd : D ≤ d) :
    WallEnvelope R B G d :=
  { X with covers := hs.trans X.covers, costW := family_mono hf hd X.costW,
           costZ := family_mono hf hd X.costZ }

def union (X : WallEnvelope R A F D) (Y : WallEnvelope R B F d) :
    WallEnvelope R (A ∪ B) F (D+d) :=
  ⟨X.W ⊔ Y.W,X.Z ⊔ Y.Z,union_subset_union X.covers Y.covers,
    union_subset X.boundW Y.boundW,union_subset X.boundZ Y.boundZ,
    family_sup X.costW Y.costW,family_sup X.costZ Y.costZ,
    measure_union_null X.nullW Y.nullW,measure_union_null X.nullZ Y.nullZ,
    X.persist.sup Y.persist⟩

theorem unions {ι : Type*} (hn : n+1 ≤ F) (s : Finset ι) (T : ι → Set (RealSpace (n+1)))
    (h : ∀ i ∈ s, Nonempty (WallEnvelope R (T i) F D)) :
    Nonempty (WallEnvelope R (⋃ i ∈ s, T i) F (s.card*D+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show Nonempty (WallEnvelope R ∅ F 1) from ⟨empty hn⟩)
  | @insert i s hi ih =>
    obtain ⟨X⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨Y⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biUnion_insert,Finset.card_insert_of_notMem hi,Nat.succ_mul]
    exact ⟨(X.union Y).mono subset_rfl le_rfl (by omega)⟩

end WallEnvelope

end

end SharpLN.Presentation
