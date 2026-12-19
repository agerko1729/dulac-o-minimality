module

public import SharpPfaffian.Extension.Shapes
public import SharpLN.BoundaryFamilies
public import SharpLN.ThinBlocks
import all SharpLN.WallBands
import all SharpLN.CellLifting

@[expose] public section

/-!
# Refining, stacking and lifting continuous cells

These are the constructions of `SharpLN.CellRefinement`, `VerticalBlocks`
and `ThinBlocks` for arbitrary languages. Only the predicates on the
resulting shapes need to change. In particular the compatibility, label,
coordinate pullback and cost estimates are those of the LN library.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {n N M L : ℕ} {X : Fin N → Set (RealSpace (n+1))}

/-- An individually vertical partition, without any requirement
on compatibility of lower-dimensional projections. -/
structure StackPartition (X : Fin N → Set (RealSpace (n+1))) (M : ℕ) where
  part : Fin M → Set (RealSpace (n+1))
  above : ∀ i, Layer (Fin.init '' part i) (part i)
  covers : ∀ x, ∃ i, x ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

namespace StackPartition

def bases (P : StackPartition X M) (i : Fin M) : Set (RealSpace n) := Fin.init '' P.part i

private theorem front_image {k : ℕ} (h : k ≤ n) (h' : k ≤ n+1) (S : Set (RealSpace (n+1))) :
    front h' '' S = front h '' (Fin.init '' S) := by
  rw [image_image]
  rfl

theorem refine (P : StackPartition X M) (Q : Partition P.bases L) :
    ∃ m ≤ M*L, ∃ C : Partition X m, ∀ i, ∃ j k, C.part i = P.part j ∩ Fin.init ⁻¹' Q.part k := by
  classical
  let I := {p : Fin M × Fin L // Q.part p.2 ⊆ P.bases p.1}
  let m := Fintype.card I
  have hm : m ≤ M*L := by
    simpa using Fintype.card_le_of_injective (fun x : I => x.val) Subtype.val_injective
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let a (i : Fin m) := (e i).val.1
  let b (i : Fin m) := (e i).val.2
  let p (i : Fin m) := P.part (a i) ∩ Fin.init ⁻¹' Q.part (b i)
  have ha (i : Fin m) : Layer (Q.part (b i)) (p i) :=
    (P.above (a i)).restrict (e i).property
  have hc (i : Fin m) : CellShape (p i) := (ha i).cell (Q.cell _)
  have hcover (x : RealSpace (n+1)) : ∃ i, x ∈ p i := by
    obtain ⟨j, hj⟩ := P.covers x
    obtain ⟨k, hk⟩ := Q.covers (Fin.init x)
    have hh : Q.part k ⊆ P.bases j := (Q.compatible k j).resolve_right
      (fun he => Set.disjoint_left.mp he hk (mem_image_of_mem _ hj))
    let v : I := ⟨(j,k), hh⟩
    refine ⟨e.symm v, ?_⟩
    simpa only [p, a, b, e.apply_symm_apply, v, mem_inter_iff, mem_preimage] using And.intro hj hk
  have hsep (i j : Fin m) (hne : i ≠ j) : Disjoint (p i) (p j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    by_cases ha : a i = a j
    · by_cases hb : b i = b j
      · exact hne (e.injective (Subtype.ext (Prod.ext ha hb)))
      · exact Set.disjoint_left.mp (Q.separate _ _ hb) hx.2 hy.2
    · exact Set.disjoint_left.mp (P.separate _ _ ha) hx.1 hy.1
  have hcy (k : ℕ) (h : k ≤ n+1) (i j : Fin m) :
      front h '' p i = front h '' p j ∨ Disjoint (front h '' p i) (front h '' p j) := by
    rcases (show k ≤ n ∨ k = n+1 by omega) with hk | rfl
    · rw [front_image hk h, front_image hk h, (ha i).projection, (ha j).projection]
      exact Q.cylindrical k hk (b i) (b j)
    · have he : front h = id := rfl
      rw [he, image_id, image_id]
      by_cases hij : i = j
      · exact Or.inl (congrArg p hij)
      · exact Or.inr (hsep i j hij)
  have hcompat (i : Fin m) (j : Fin N) : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases P.compatible (a i) j with hs | hd
    · exact .inl (inter_subset_left.trans hs)
    · exact .inr (hd.mono_left inter_subset_left)
  exact ⟨m, hm, ⟨p, hc, fun i => (hc i).connected, hcover, hsep, hcy, hcompat⟩,
    fun i => ⟨a i, b i, rfl⟩⟩

/-- Exact sharp costs of a final common refinement. -/
theorem refine_cost {A : Assignment} {F D G d : ℕ} (P : StackPartition X M)
    (Q : Partition P.bases L)
    (hp : ∀ i, Cost A (n+1) (P.part i) F D) (hq : ∀ i, Cost A n (Q.part i) G d) :
    ∃ m ≤ M*L, ∃ C : Partition X m, ∀ i, Cost A (n+1) (C.part i) (max F (G+1)) (D+d) := by
  obtain ⟨m, hm, C, hC⟩ := P.refine Q
  refine ⟨m, hm, C, ?_⟩
  intro i
  obtain ⟨j, k, he⟩ := hC i
  rw [he]
  exact (hp j).inter (hq k).last

end StackPartition

section

variable {n k F D : ℕ} {B : Set (RealSpace n)}
variable {f : Fin k → RealSpace n → ℝ}

theorem sector_above (h : ∀ i, ContinuousOn (f i) B)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (m : Fin (k+1)) : Layer B (sector B f m) := by
  apply Layer.between
  · intro g hg
    obtain ⟨i,_,rfl⟩ := lower_mem hg
    exact h i
  · intro g hg
    obtain ⟨i,_,rfl⟩ := upper_mem hg
    exact h i
  · intro g hg g' hg' x hx
    obtain ⟨i,hi,rfl⟩ := lower_mem hg
    obtain ⟨j,hj,rfl⟩ := upper_mem hg'
    exact ho x hx (by omega)

theorem stack_above (h : ∀ i, ContinuousOn (f i) B)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (i : StackIndex k) : Layer B (stack B f i) := by
  cases i with
  | inl i => exact .graph (h i)
  | inr i => exact sector_above h ho i

end

section

variable {n N k M m F D : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {X : Fin N → Set (RealSpace (n+1))}

structure StackBlock (X : Fin N → Set (RealSpace (n+1))) (B : Set (RealSpace n)) (m : ℕ) where
  part : Fin m → Set (RealSpace (n+1))
  fits : ∀ i, part i ⊆ Fin.init ⁻¹' B
  above : ∀ i, Layer (Fin.init '' part i) (part i)
  covers : ∀ z : RealSpace (n+1), Fin.init z ∈ B → ∃ i, z ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

theorem stack_block {f : Fin k → RealSpace n → ℝ} (hk : 0 < k)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (hs : ∀ i, ContinuousOn (f i) B)
    (hb : ∀ j, onBase B (boundaryHeights (X j)) ⊆ walls B f)
    (hl : ∀ j i T, T = X j ∨ T = rightLabel (X j) ∨ T = leftLabel (X j) →
      sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T)
    (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) :
    ∃ P : StackBlock X B (2*k+1), ∀ i, Cost A (n+1) (P.part i) (F+n+3) (2*(D+5)) := by
  classical
  have ht : Fintype.card (StackIndex k) = 2*k+1 := by simp [StackIndex]; omega
  let e : Fin (2*k+1) ≃ StackIndex k := ht ▸ (Fintype.equivFin (StackIndex k)).symm
  let p i := stack B f (e i)
  have ha i : Layer B (p i) := stack_above hs ho _
  have hg i : Layer (Fin.init '' p i) (p i) := by rw [(ha i).projection]; exact ha i
  have hc (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) : ∃ i, z ∈ p i := by
    obtain ⟨i,hi⟩ := stack_covers ho z hz
    exact ⟨e.symm i,by simpa [p] using hi⟩
  have hd i j (h : i ≠ j) : Disjoint (p i) (p j) :=
    Set.disjoint_left.mpr fun _ hx hy => h (e.injective (stack_unique ho hx hy))
  exact ⟨⟨p,fun i _ hx => (ha i).base hx,hg,hc,hd,
    fun i j => stack_compatible hk ho (hb j) (hl j) _⟩,fun i => stack_cost hn hB hf _⟩

theorem assemble_blocks (b : Fin m → Set (RealSpace n))
    (hcover : ∀ x, ∃ i, x ∈ b i) (hdis : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hblocks : ∀ i, ∃ l ≤ M, ∃ P : StackBlock X (b i) l,
      ∀ j, Cost A (n+1) (P.part j) F D) :
    ∃ L ≤ m*M, ∃ P : StackPartition X L, ∀ j, Cost A (n+1) (P.part j) F D := by
  classical
  choose l hl C hC using hblocks
  let I := Σ i : Fin m, Fin (l i)
  let L := Fintype.card I
  have hL : L ≤ m*M := calc
    _ = ∑ i, l i := by simp [L,I,Fintype.card_sigma]
    _ ≤ ∑ _i : Fin m, M := Finset.sum_le_sum fun i _ => hl i
    _ = _ := by simp
  let e := (Fintype.equivFin I).symm
  let p (i : I) := (C i.1).part i.2
  have hc (z : RealSpace (n+1)) : ∃ i : Fin L, z ∈ p (e i) := by
    obtain ⟨i,hi⟩ := hcover (Fin.init z)
    obtain ⟨j,hj⟩ := (C i).covers z hi
    refine ⟨e.symm ⟨i,j⟩,?_⟩
    rw [e.apply_symm_apply]
    exact hj
  have hd (i j : I) (h : i ≠ j) : Disjoint (p i) (p j) := by
    obtain ⟨a,r⟩ := i
    obtain ⟨d,s⟩ := j
    by_cases ha : a = d
    · subst d
      exact (C a).separate r s (fun he => h (he ▸ rfl))
    · exact Set.disjoint_left.mpr fun _ hx hy =>
        Set.disjoint_left.mp (hdis _ _ ha) ((C a).fits r hx) ((C d).fits s hy)
  exact ⟨L,hL,⟨fun i => p (e i),fun i => (C _).above _,hc,
    fun i j h => hd _ _ (fun he => h (e.injective he)),fun i j => (C _).compatible _ j⟩,
    fun i => hC _ _⟩

theorem labeled_block {f : Fin k → RealSpace n → ℝ} (hN : 0 < N) (hne : B.Nonempty)
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (hs : ∀ i, ContinuousOn (f i) B)
    (hw : walls B f = ⋃ j, onBase B (withZero (X j)))
    (hl : ∀ i T, T ∈ range (labels X) → sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T)
    (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) :
    ∃ P : StackBlock X B (2*k+1), ∀ i, Cost A (n+1) (P.part i) (F+n+3) (2*(D+5)) := by
  have hk : 0 < k := by
    obtain ⟨x,hx⟩ := hne
    have hh : Fin.snoc x 0 ∈ walls B f := by
      rw [hw]
      apply mem_iUnion_of_mem (⟨0,hN⟩ : Fin N)
      simp [onBase,withZero,hx]
    obtain ⟨i,_⟩ := mem_iUnion.mp hh
    have := i.isLt
    omega
  refine stack_block hk ho hs ?_ ?_ hn hB hf
  · intro j z hz
    rw [hw]
    exact mem_iUnion_of_mem j ⟨hz.1,Or.inl hz.2⟩
  · intro j i T hT
    apply hl i
    rcases hT with rfl | rfl | rfl
    · exact ⟨(j,false,true),rfl⟩
    · exact ⟨(j,true,true),rfl⟩
    · exact ⟨(j,true,false),rfl⟩

end

open Presentation.CellChart in
theorem layer_pull {n k : ℕ} {B P : Set (RealSpace n)} {T : Set (RealSpace k)}
    (c : CellChart B k) (ht : MapsTo (project c.index) P T)
    {S : Set (RealSpace (k+1))} (hs : Layer T S) : Layer P (c.liftAbove P S) := by
  cases hs with
  | graph hf =>
    rw [graph_liftAbove c ht]
    exact .graph (hf.comp (continuous_project c.index).continuousOn ht)
  | @between lo hi hl hu ho =>
    rw [band_pull c ht]
    have hw (v : Wall k) (hv : ∀ f ∈ v, ContinuousOn f T) : ∀ g ∈ c.wall v, ContinuousOn g P := by
      cases v with
      | none => simp [wall]
      | some f => simpa [wall] using (hv f rfl).comp (continuous_project c.index).continuousOn ht
    refine .between (hw lo hl) (hw hi hu) ?_
    cases lo with
    | none => simp [wall]
    | some f =>
      cases hi with
      | none => simp [wall]
      | some g =>
        simpa [wall] using (show ∀ x ∈ P, f (project c.index x) < g (project c.index x) from
          fun x hx => ho f rfl g rfl _ (ht hx))

variable {n N k m F D G d : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {X : Fin N → Set (RealSpace (n+1))}

theorem block_of_chart (c : CellChart B k) (Q : Partition (c.projected X) m)
    (hB : Cost A n B F D) (hk : k+1 ≤ G)
    (hc : ∀ i, Cost A (k+1) (Q.part i) G d) :
    ∃ P : StackBlock X B m, ∀ j, Cost A (n+1) (P.part j) (max (F+1) (G+n+1)) (D+d+2) := by
  let p i := c.liftAbove B (Q.part i)
  have ha (i) : Layer (Fin.init '' p i) (p i) := by
    let T := Fin.init '' Q.part i
    let H := c.lift T
    obtain ⟨_,ht'⟩ := split_cell (Q.cell i)
    have he : p i = c.liftAbove H (Q.part i) := by
      ext z
      constructor
      · rintro ⟨hz,hh⟩
        have he := ht'.base hh
        rw [c.extendIndex_eq,Fin.init_snoc] at he
        exact ⟨⟨hz,he⟩,hh⟩
      · exact fun h => ⟨h.1.1,h.2⟩
    have hshape := layer_pull c (P := H) (fun _ hz => hz.2) ht'
    rw [he,hshape.projection]
    exact hshape
  have hcover (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) : ∃ i, z ∈ p i := by
    obtain ⟨i,hi⟩ := Q.covers (project c.extendIndex z)
    exact ⟨i,hz,hi⟩
  have hsep i j (hne : i ≠ j) : Disjoint (p i) (p j) :=
    Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (Q.separate i j hne) hi.2 hj.2
  have hcompat i j : p i ⊆ X j ∨ Disjoint (p i) (X j) := by
    rcases Q.compatible i j with hh | hh
    · exact .inl fun _ hi => (c.projected_iff j hi.1).mp (hh hi.2)
    · exact .inr (Set.disjoint_left.mpr fun _ hi hj =>
        Set.disjoint_left.mp hh hi.2 ((c.projected_iff j hi.1).mpr hj))
  refine ⟨⟨p,fun _ _ hi => hi.1,ha,hcover,hsep,hcompat⟩,fun j => ?_⟩
  exact (hB.last.inter (Formula.pullback (hc j) hk (fun i => .inl (c.extendIndex i)))).enlarge
    (by omega) (by omega)

end SharpLN.Extension
