module

public import SharpLN.CellFrontier
import all SharpLN.VerticalCells

@[expose] public section

/-!
# Continuous cylindrical cells

The LN cell predicate includes definability in the LN language. For an
extension we need the same geometry with definability in its own language.
This module isolates the topological statements of `SharpLN.Cells`,
`VerticalCells`, `CellCharts` and `CellFrontier`. The cell bounds include
a cost in the new assignment for each part. Finite wall graphs can then
be recovered in the same language from the costs of the bands.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {n : ℕ} {B C : Set (RealSpace n)} {S : Set (RealSpace (n+1))}

/-- Shape only. The language of the boundary graphs is determined by the costed cell. -/
inductive CellShape : {n : ℕ} → Set (RealSpace n) → Prop where
  | start : CellShape (univ : Set (RealSpace 0))
  | graph {n : ℕ} {B : Set (RealSpace n)} {f : RealSpace n → ℝ} :
      CellShape B → ContinuousOn f B → CellShape (sectionGraph B f)
  | between {n : ℕ} {B : Set (RealSpace n)} {lo hi : Wall n} :
      CellShape B → (∀ f ∈ lo, ContinuousOn f B) → (∀ g ∈ hi, ContinuousOn g B) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ B, f x < g x) → CellShape (band B lo hi)

/-- A vertical graph or band with continuously defined walls. -/
inductive Layer (B : Set (RealSpace n)) : Set (RealSpace (n+1)) → Prop where
  | graph {f : RealSpace n → ℝ} :
      ContinuousOn f B → Layer B (sectionGraph B f)
  | between {lo hi : Wall n} :
      (∀ f ∈ lo, ContinuousOn f B) → (∀ g ∈ hi, ContinuousOn g B) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ B, f x < g x) → Layer B (band B lo hi)

theorem Layer.cell (h : Layer B S) (hc : CellShape B) : CellShape S := by
  cases h with
  | graph hf => exact .graph hc hf
  | between hl hu ho => exact .between hc hl hu ho

theorem Layer.base (h : Layer B S) {z : RealSpace (n+1)} (hz : z ∈ S) : Fin.init z ∈ B := by
  cases h <;> exact hz.1

theorem Layer.exists_section (h : Layer B S) :
    ∃ f : RealSpace n → ℝ, ContinuousOn f B ∧ ∀ x ∈ B, Fin.snoc x (f x) ∈ S := by
  cases h with
  | @graph f hf => exact ⟨f, hf, fun x hx => by simp [sectionGraph, hx]⟩
  | @between lo hi hl hu ho =>
    cases lo with
    | none =>
      cases hi with
      | none => exact ⟨fun _ => 0, continuousOn_const, fun x hx => by simp [band, hx]⟩
      | some g =>
        refine ⟨fun x => g x - 1, (hu g rfl).sub continuousOn_const, ?_⟩
        intro x hx
        simp [band, hx]
    | some f =>
      cases hi with
      | none =>
        refine ⟨fun x => f x + 1, (hl f rfl).add continuousOn_const, ?_⟩
        intro x hx
        simp [band, hx]
      | some g =>
        refine ⟨fun x => (f x + g x) / 2, ((hl f rfl).add (hu g rfl)).div_const _, ?_⟩
        intro x hx
        have hh := ho f rfl g rfl x hx
        simp [band, hx]
        constructor <;> linarith

theorem Layer.projection (h : Layer B S) : Fin.init '' S = B := by
  obtain ⟨f, _, hf⟩ := h.exists_section
  exact Subset.antisymm (image_subset_iff.mpr (fun _ hz => h.base hz))
    (fun x hx => ⟨_, hf x hx, Fin.init_snoc _ _⟩)

theorem Layer.fiber (h : Layer B S) (x : RealSpace n) :
    IsPreconnected {t : ℝ | Fin.snoc x t ∈ S} := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  intro a ha b hb t ht
  cases h with
  | graph hf =>
    simp only [mem_ofPred_eq, sectionGraph, Fin.init_snoc, Fin.snoc_last] at ha hb ⊢
    rw [ha.2, hb.2] at ht
    exact ⟨ha.1, le_antisymm ht.2 ht.1⟩
  | between hl hu ho =>
    simp only [mem_ofPred_eq, band, Fin.init_snoc, Fin.snoc_last] at ha hb ⊢
    exact ⟨ha.1, fun f hf => (ha.2.1 f hf).trans_le ht.1, fun g hg => ht.2.trans_lt (hb.2.2 g hg)⟩

theorem Layer.connected (h : Layer B S) (hB : IsConnected B) : IsConnected S := by
  obtain ⟨f, hf, hsub⟩ := h.exists_section
  let g (x : RealSpace n) : RealSpace (n+1) := Fin.snoc x (f x)
  have hc : IsConnected (g '' B) := hB.image _ (snoc_continuousOn hf)
  have hs : g '' B ⊆ S := image_subset_iff.mpr hsub
  obtain ⟨z, hz⟩ := hc.1
  refine ⟨⟨z, hs hz⟩, isPreconnected_of_forall z ?_⟩
  intro y hy
  let x := Fin.init y
  let t (a : ℝ) : RealSpace (n+1) := Fin.snoc x a
  let T := t '' (t ⁻¹' S)
  have hx : x ∈ B := h.base hy
  have hT : IsPreconnected T := (h.fiber x).image t (snoc_continuous x).continuousOn
  have he : (g '' B ∩ T).Nonempty := ⟨g x, mem_image_of_mem _ hx, f x, hsub x hx, rfl⟩
  have hy' : y ∈ T := by
    refine ⟨y (Fin.last _), ?_, Fin.snoc_init_self _⟩
    change Fin.snoc (Fin.init y) (y (Fin.last _)) ∈ S
    rwa [Fin.snoc_init_self]
  exact ⟨g '' B ∪ T, union_subset hs (image_preimage_subset _ _), Or.inl hz, Or.inr hy',
    IsPreconnected.union' he hc.2 hT⟩

theorem CellShape.connected {n : ℕ} {S : Set (RealSpace n)} (h : CellShape S) : IsConnected S := by
  induction h with
  | start => exact isConnected_univ
  | graph _ hf ih => exact (Layer.graph hf).connected ih
  | between _ hl hu ho ih => exact (Layer.between hl hu ho).connected ih

theorem Layer.restrict (h : Layer B S) (hs : C ⊆ B) :
    Layer C (S ∩ Fin.init ⁻¹' C) := by
  cases h with
  | @graph f hf =>
    have he : sectionGraph B f ∩ Fin.init ⁻¹' C = sectionGraph C f := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hs hz.1, hz.2⟩, hz.1⟩⟩
    rw [he]
    exact .graph (hf.mono hs)
  | @between lo hi hl hu ho =>
    have he : band B lo hi ∩ Fin.init ⁻¹' C = band C lo hi := by
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨hs hz.1, hz.2⟩, hz.1⟩⟩
    rw [he]
    exact .between (fun f hf => (hl f hf).mono hs)
      (fun g hg => (hu g hg).mono hs) (fun f hf g hg x hx => ho f hf g hg x (hs hx))

theorem split_cell {S : Set (RealSpace (n+1))} (h : CellShape S) :
    CellShape (Fin.init '' S) ∧ Layer (Fin.init '' S) S := by
  cases h with
  | graph hB hf =>
    rw [(Layer.graph hf).projection]
    exact ⟨hB, .graph hf⟩
  | between hB hl hu ho =>
    rw [(Layer.between hl hu ho).projection]
    exact ⟨hB, .between hl hu ho⟩

/-- A finite cylindrical partition of the whole space. Equal or
disjoint projections are required in *every* lower dimension. -/
structure Partition {N : ℕ} (X : Fin N → Set (RealSpace n)) (m : ℕ) where
  part : Fin m → Set (RealSpace n)
  cell : ∀ i, CellShape (part i)
  connected : ∀ i, IsConnected (part i)
  covers : ∀ x, ∃ i, x ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cylindrical : ∀ k (h : k ≤ n) i j,
    front h '' part i = front h '' part j ∨ Disjoint (front h '' part i) (front h '' part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

theorem Partition.components {N m : ℕ} {X : Fin N → Set (RealSpace n)}
    (P : Partition X m) (j : Fin N) : b₀ (X j) ≤ m := by
  apply components_of_cover P.part (fun i => (P.connected i).2)
  intro x hx
  obtain ⟨i, hi⟩ := P.covers x
  rcases P.compatible i j with hs | hd
  · exact ⟨i, hi, hs⟩
  · exact (Set.disjoint_left.mp hd hi hx).elim

/-- Family size enters only the number of cells, never the cost of
an individual cell. -/
def CellEstimate (A : Assignment) (E U : ℕ → ℕ) : Prop :=
  ∀ n N F D (X : Fin N → Set (RealSpace n)), 0 < N → (∀ i, A n (X i) F D) →
    ∃ m ≤ (N+D+2)^E F, ∃ P : Partition X m,
      ∀ i, A n (P.part i) (U F) ((D+2)^E F)

theorem CellEstimate.components {A : Assignment} {E U : ℕ → ℕ}
    (hc : CellEstimate A E U) {X : Set (RealSpace n)} {F D : ℕ}
    (hx : A n X F D) : b₀ X ≤ (↑((D+2)^(2*E F)) : ℕ∞) := by
  obtain ⟨m, hm, P, _⟩ := hc n 1 F D (fun _ => X) (by decide) (fun _ => hx)
  have hb : 1+D+2 ≤ (D+2)^2 := by nlinarith
  have hh : m ≤ (D+2)^(2*E F) := by
    rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left hb _)
  exact (P.components 0).trans (by exact_mod_cast hh)

theorem cell_chart (h : CellShape B) : ∃ k ≤ n, Nonempty (CellChart B k) := by
  induction h with
  | start => exact ⟨0, le_rfl, ⟨.ofOpen isOpen_univ⟩⟩
  | graph _ hf ih =>
    obtain ⟨k, hk, ⟨c⟩⟩ := ih
    exact ⟨k, by omega, ⟨c.graphChart hf⟩⟩
  | between _ hl hu _ ih =>
    obtain ⟨k, hk, ⟨c⟩⟩ := ih
    exact ⟨k+1, by omega, ⟨c.bandChart (fun f hf => (hl f hf)) (fun g hg => (hu g hg))⟩⟩

theorem thin_chart (hb : CellShape B) (ho : ¬ IsOpen B) : ∃ k < n, Nonempty (CellChart B k) := by
  obtain ⟨k,hk,⟨c⟩⟩ := cell_chart hb
  refine ⟨k,lt_of_le_of_ne hk ?_,⟨c⟩⟩
  intro h
  subst k
  exact ho (c.open_of_surjective (Finite.surjective_of_injective c.index.injective))

theorem frontier_of_cells {m : ℕ} {S : Set (RealSpace n)} (A : Fin m → Set (RealSpace n))
    (hc : ∀ i, CellShape (A i)) (hcov : ∀ x, ∃ i, x ∈ A i)
    (hs : ∀ i, A i ⊆ S ∨ Disjoint (A i) S) : Dense (frontier S)ᶜ := by
  let T := {i : Fin m // ¬ IsOpen (A i)}
  have hd (i : T) : Dense (closure (A i))ᶜ := by
    obtain ⟨_,_,⟨c⟩⟩ := cell_chart (hc i)
    exact c.open_or_thin.resolve_left i.property
  apply (dense_iInter_of_isOpen (fun i : T => isClosed_closure.isOpen_compl) hd).mono
  intro x hx he
  obtain ⟨i,hi⟩ := hcov x
  have ho : IsOpen (A i) := by
    by_contra hn
    exact mem_iInter.mp hx (⟨i,hn⟩ : T) (subset_closure hi)
  rw [frontier_eq_closure_inter_closure] at he
  rcases hs i with hh | hh
  · obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he.2 (A i) ho hi
    exact hy' (hh hy)
  · obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he.1 (A i) ho hi
    exact Set.disjoint_left.mp hh hy hy'

theorem frontier_of_decomposition {N m : ℕ} {X : Fin N → Set (RealSpace n)}
    (P : Partition X m) (j : Fin N) : Dense (frontier (X j))ᶜ :=
  frontier_of_cells P.part P.cell P.covers (fun i => P.compatible i j)

end SharpLN.Extension
