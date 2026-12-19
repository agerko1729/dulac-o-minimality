module

public import SharpPfaffian.Extension.Shapes
public import SharpLN.ExhaustedWalls
import all SharpLN.VerticalCells

@[expose] public section

/-!
# Continuous sections inside a thin cylindrical set

Over an open base cell, only sections of the partition can
lie in the thin set. The graph of a continuous selection is
connected over that cell. Since the candidate sections are
disjoint and relatively closed, exactly one of them is chosen.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {n m : ℕ} {B G : Set (RealSpace n)} {Z Y : Set (RealSpace (n+1))}
  {f : RealSpace n → ℝ}

theorem section_thin (G : Set (RealSpace n)) (f : RealSpace n → ℝ) : Dense (sectionGraph G f)ᶜ := by
  intro x
  refine mem_closure_iff.mpr fun U hu hx => ?_
  let t (a : ℝ) : RealSpace (n+1) := Fin.snoc (Fin.init x) a
  have ht : IsOpen (t ⁻¹' U) := hu.preimage (snoc_continuous _)
  have ha : x (Fin.last n) ∈ t ⁻¹' U := by change Fin.snoc _ _ ∈ U; rwa [Fin.snoc_init_self]
  obtain ⟨y,hy,hy'⟩ := (dense_compl_singleton (f (Fin.init x))).inter_open_nonempty _ ht ⟨_,ha⟩
  exact ⟨t y,hy,fun hz => hy' (by simpa [t] using hz.2)⟩

theorem section_of_thin (l : Layer B Z) (ho : IsOpen B) (hne : Z.Nonempty)
    (hs : Z ⊆ Y) (hd : Dense Yᶜ) :
    ∃ g, ContinuousOn g B ∧ Z = sectionGraph B g := by
  cases l with
  | graph hg => exact ⟨_,hg,rfl⟩
  | between hl hu _ =>
    let c := (CellChart.ofOpen ho).bandChart hl hu
    have h := c.open_of_surjective (Finite.surjective_of_injective c.index.injective)
    obtain ⟨z,hz,hn⟩ := hd.inter_open_nonempty _ h hne
    exact (hn (hs hz)).elim

variable (P : Partition (fun _ : Fin 1 => Y) m)

private theorem same_base (i j : Fin m) {x : RealSpace n}
    (hi : x ∈ Fin.init '' P.part i) (hj : x ∈ Fin.init '' P.part j) :
    Fin.init '' P.part i = Fin.init '' P.part j := by
  rcases P.cylindrical n (Nat.le_succ n) i j with he | hd
  · exact he
  · exact (Set.disjoint_left.mp hd hi hj).elim

theorem open_base_dense : Dense {x : RealSpace n | ∀ i, x ∈ Fin.init '' P.part i → IsOpen (Fin.init '' P.part i)} := by
  let I := {i : Fin m // ¬ IsOpen (Fin.init '' P.part i)}
  have h (i : I) : Dense (closure (Fin.init '' P.part i))ᶜ := by
    obtain ⟨_,_,⟨c⟩⟩ := cell_chart (split_cell (P.cell i)).1
    exact c.open_or_thin.resolve_left i.property
  apply (dense_iInter_of_isOpen (fun _ => isClosed_closure.isOpen_compl) h).mono
  intro x hx i hi
  by_contra hn
  exact mem_iInter.mp hx (⟨i,hn⟩ : I) (subset_closure hi)

theorem whole_section (hf : ContinuousOn f G) (hs : sectionGraph G f ⊆ Y)
    (hb : Y ⊆ Fin.init ⁻¹' G) (hd : Dense Yᶜ) (i : Fin m) (ho : IsOpen (Fin.init '' P.part i))
    (hne : (P.part i ∩ sectionGraph G f).Nonempty) : P.part i ⊆ sectionGraph G f := by
  let B := Fin.init '' P.part i
  obtain ⟨x,hx,hx'⟩ := hne
  have hi : P.part i ⊆ Y := (P.compatible i 0).resolve_right fun hn => Set.disjoint_left.mp hn hx (hs hx')
  have hB : B ⊆ G := image_subset_iff.mpr (hi.trans hb)
  let S := sectionGraph B f
  have hS : S ⊆ sectionGraph G f := fun _ hz => ⟨hB hz.1,hz.2⟩
  have hxS : x ∈ S := ⟨mem_image_of_mem _ hx,hx'.2⟩
  have hconn : IsPreconnected S := ((Layer.graph (hf.mono hB)).connected (split_cell (P.cell i)).1.connected).2
  have hgraph (j : Fin m) (he : Fin.init '' P.part j = B) (hj : P.part j ⊆ Y) :
      ∃ g, ContinuousOn g B ∧ P.part j = sectionGraph B g := by
    have hl := (split_cell (P.cell j)).2
    rw [he] at hl
    exact section_of_thin hl ho (P.connected j).1 hj hd
  have hclosed (j : Fin m) (he : Fin.init '' P.part j = B) (hj : P.part j ⊆ Y)
      {z : RealSpace (n+1)} (hz : z ∈ S) (hc : z ∈ closure (P.part j)) : z ∈ P.part j := by
    obtain ⟨g,hg,he⟩ := hgraph j he hj
    rw [he] at hc ⊢
    exact (Set.ext_iff.mp (section_closure hg) z).mp ⟨hc,hz.1⟩
  let J := {j : Fin m // j ≠ i ∧ Fin.init '' P.part j = B ∧ P.part j ⊆ Y}
  let V := ⋃ j : J, closure (P.part j.val)
  have hcov : S ⊆ closure (P.part i) ∪ V := by
    intro z hz
    obtain ⟨j,hj⟩ := P.covers z
    by_cases he : j = i
    · exact Or.inl (subset_closure (he ▸ hj))
    have hji := same_base P j i (mem_image_of_mem _ hj) hz.1
    have hjY := (P.compatible j 0).resolve_right fun hn => Set.disjoint_left.mp hn hj (hs (hS hz))
    exact Or.inr (mem_iUnion_of_mem (⟨j,he,hji,hjY⟩ : J) (subset_closure hj))
  have hdis : S ∩ (closure (P.part i) ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,hc,hv⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (P.separate j i j.property.1)
      (hclosed j j.property.2.1 j.property.2.2 hz hj) (hclosed i rfl hi hz hc)
  have hsub : S ⊆ closure (P.part i) := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _ isClosed_closure
      (isClosed_iUnion_of_finite fun _ => isClosed_closure) hcov hdis with h | h
    · exact h
    · exact (show x ∈ (∅ : Set _) from hdis ▸ ⟨hxS,subset_closure hx,h hxS⟩).elim
  have ht : S ⊆ P.part i := fun _ hz => hclosed i rfl hi hz (hsub hz)
  obtain ⟨g,hg,he⟩ := hgraph i rfl hi
  rw [he] at ht ⊢
  intro z hz
  have hw : Fin.snoc (Fin.init z) (f (Fin.init z)) ∈ S := by simp [S,sectionGraph,hz.1]
  have heq : f (Fin.init z) = g (Fin.init z) := by simpa using (ht hw).2
  exact ⟨hB hz.1,hz.2.trans heq.symm⟩

end
end SharpLN.Triangular
