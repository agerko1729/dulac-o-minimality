module

public import SharpPfaffian.Smooth.Continuity

@[expose] public section

/-!
# Coordinate projections and isolated vertical graphs

Test the size of a set by asking which of its coordinate images
have interior. At the largest such size, adding any one coordinate
gives a relation with empty interior. Above open bases a cylindrical
partition of that relation consists of isolated graph sections.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

namespace Smooth

variable {k m : ℕ} {e : Fin k ↪ Fin m} {S : Set (RealSpace m)}

/-- No coordinate projection onto k variables has interior. -/
def Small (S : Set (RealSpace m)) (k : ℕ) :=
  ∀ e : Fin k ↪ Fin m, interior (project e '' S) = ∅

theorem small_top (S : Set (RealSpace m)) : Small S (m+1) := by
  intro e
  have he := Fintype.card_le_of_injective e e.injective
  simp at he

theorem small_zero (h : Small S 0) : S = ∅ := by
  by_contra hn
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
  let e : Fin 0 ↪ Fin m := Function.Embedding.ofIsEmpty
  have he : project e '' S = univ :=
    eq_univ_of_forall fun y => ⟨x, hx, Subsingleton.elim _ _⟩
  have hh := h e
  rw [he, interior_univ] at hh
  exact Set.univ_nonempty.ne_empty hh

def slot (e : Fin k ↪ Fin m) (i : Fin m) (x : RealSpace m) : RealSpace (k+1) :=
  Fin.snoc (project e x) (x i)

theorem slot_eq (e : Fin k ↪ Fin m) (i : Fin m) :
    slot e i = fun x => x ∘ Fin.snoc (⇑e) i := by
  funext x
  refine funext (Fin.lastCases ?_ (fun j => ?_)) <;> simp [slot, project]

theorem slot_continuous (e : Fin k ↪ Fin m) (i : Fin m) : Continuous (slot e i) := by
  rw [slot_eq]
  exact continuous_pi fun _ => continuous_apply _

theorem Small.slot (h : Small S (k+1)) (e : Fin k ↪ Fin m) (i : Fin m) :
    interior (slot e i '' S) = ∅ := by
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    let f : RealSpace k → ℝ := fun x => x j
    let c := (CellChart.ofOpen (isOpen_univ : IsOpen (univ : Set (RealSpace k)))).graphChart
      (f := f) (continuous_apply j).continuousOn
    have ho : ∀ t, c.index t ≠ Fin.last k := by
      intro t
      exact Fin.castSucc_ne_last t
    have ht : Smooth.slot e (e j) '' S ⊆ sectionGraph univ f := by
      rintro _ ⟨z, _, rfl⟩
      simp [Smooth.slot, sectionGraph, f, project]
    by_contra hn
    obtain ⟨x, hx, hx'⟩ := (c.thin_of_omitted ho).exists_mem_open isOpen_interior
      (Set.nonempty_iff_ne_empty.mpr hn)
    exact hx (subset_closure (ht (interior_subset hx')))
  · let d : Fin (k+1) ↪ Fin m :=
      ⟨Fin.snoc (⇑e) i, Fin.snoc_injective_of_injective e.injective hi⟩
    rw [slot_eq]
    exact h d

variable {B : Set (RealSpace k)} {T Y : Set (RealSpace (k+1))}

theorem layer_graph (h : Layer B T) (ho : IsOpen B) (hT : T.Nonempty)
    (ht : T ⊆ Y) (hy : interior Y = ∅) :
    ∃ g, ContinuousOn g B ∧ T = sectionGraph B g := by
  cases h with
  | graph hf => exact ⟨_, hf, rfl⟩
  | between hl hu _ =>
    let c := (CellChart.ofOpen ho).bandChart hl hu
    have hh := c.open_of_surjective (Finite.surjective_of_injective c.index.injective)
    have he := interior_maximal ht hh
    rw [hy] at he
    exact (hT.ne_empty (subset_empty_iff.mp he)).elim

private theorem graph_above {g : RealSpace k → ℝ} (hg : ContinuousOn g B) (ho : IsOpen B)
    {x : RealSpace (k+1)} (hx : x ∈ closure (sectionGraph B g)) (hb : Fin.init x ∈ B) :
    x ∈ sectionGraph B g := by
  let c := (CellChart.ofOpen ho).graphChart hg
  apply c.over_image hx
  change Fin.init x ∈ Fin.init '' sectionGraph B g
  rwa [(Layer.graph hg).projection]

theorem graph_isolated {M : ℕ} (P : Partition (fun _ : Fin 1 => Y) M)
    (hY : interior Y = ∅) (i : Fin M) (ho : IsOpen (Fin.init '' P.part i))
    {x : RealSpace (k+1)} (hx : x ∈ P.part i) :
    ∀ᶠ y in 𝓝 x, y ∈ Y → y ∈ P.part i := by
  have hxi : Fin.init x ∈ Fin.init '' P.part i := mem_image_of_mem _ hx
  have hs (j : Fin M) : ∀ᶠ y in 𝓝 x, y ∈ Y → y ∈ P.part j → j = i := by
    rcases P.compatible j 0 with ht | ht
    · by_cases he : j = i
      · exact .of_forall fun _ _ _ => he
      have hc : Fin.init '' P.part i = Fin.init '' P.part j ∨
          Disjoint (Fin.init '' P.part i) (Fin.init '' P.part j) :=
        P.cylindrical k (Nat.le_succ k) i j
      rcases hc with hc | hc
      · have ho' := hc ▸ ho
        obtain ⟨g, hg, hg'⟩ := layer_graph (split_cell (P.cell j)).2 ho' (P.connected j).1 ht hY
        have hn : x ∉ closure (P.part j) := by
          intro h
          have hy := graph_above hg ho' (hg' ▸ h) (hc ▸ hxi)
          exact Set.disjoint_left.mp (P.separate j i he) (hg'.symm ▸ hy) hx
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy _ hj
        exact (hy (subset_closure hj)).elim
      · filter_upwards [(CellChart.init_cont.tendsto x).eventually (ho.mem_nhds hxi)] with y hy _ hj
        exact (Set.disjoint_left.mp hc hy (mem_image_of_mem _ hj)).elim
    · exact .of_forall fun _ hy hj => (Set.disjoint_left.mp ht hj hy).elim
  filter_upwards [eventually_all.mpr hs] with y hy hm
  obtain ⟨j, hj⟩ := P.covers y
  rwa [hy j hm hj] at hj

end Smooth

end SharpLN.Extension
