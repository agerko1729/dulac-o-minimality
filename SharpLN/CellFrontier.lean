module

public import SharpLN.CellCharts
import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

@[expose] public section

/-!
# Empty interior of definable frontiers in the base (§9.3)

The induction on ambient arity needs this qualitative fact only
in the base. A chart either omits no coordinate or has nowhere
dense domain. A finite decomposition compatible with one test
set thus suffices without an o-minimal dimension theorem.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k : ℕ} {B : Set (RealSpace n)}

namespace CellChart

theorem open_of_surjective (c : CellChart B k) (h : Function.Surjective c.index) : IsOpen B := by
  have he : project c.index ⁻¹' (project c.index '' B) = B := by
    ext x
    constructor
    · rintro ⟨z,hz,he⟩
      have he' : z = x := by
        funext j
        obtain ⟨i,rfl⟩ := h j
        exact congrFun he i
      exact he' ▸ hz
    · exact fun hx => ⟨x,hx,rfl⟩
  exact he ▸ c.open_image.preimage (continuous_project _)

theorem thin_of_omitted (c : CellChart B k) {j : Fin n} (h : ∀ i, c.index i ≠ j) :
    Dense (closure B)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro U ho hne
  apply inter_compl_nonempty_iff.mpr
  intro hs
  obtain ⟨y,hy⟩ := hne
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp (hs hy) U ho hy
  let g (t : ℝ) (i : Fin n) := if i = j then t else x i
  have hg : Continuous g := by
    apply continuous_pi
    intro i
    by_cases hi : i = j
    · simp only [g, ite_eq_left hi]
      exact continuous_id
    · simp only [g, ite_eq_right hi]
      exact continuous_const
  have hp (t) : project c.index (g t) = project c.index x := by
    funext i
    exact ite_eq_right (h i)
  have he : g ⁻¹' U = {x j} := by
    ext t
    constructor
    · intro ht
      have ht' : g t ∈ B := c.over_image (hs ht) ((hp t).symm ▸ mem_image_of_mem _ hx')
      have heq : g t = x := by rw [← c.recover _ ht', hp, c.recover _ hx']
      simpa only [g, ite_eq_left rfl, mem_singleton_iff] using congrFun heq j
    · intro ht
      rw [mem_singleton_iff] at ht
      have heq : g t = x := by
        funext i
        by_cases hi : i = j <;> simp [g, hi, ht]
      exact show g t ∈ U from heq.symm ▸ hx
  exact not_isOpen_singleton (x j) (he ▸ ho.preimage hg)

theorem open_or_thin (c : CellChart B k) : IsOpen B ∨ Dense (closure B)ᶜ := by
  by_cases h : ∀ j, ∃ i, c.index i = j
  · exact .inl (c.open_of_surjective h)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact .inr (c.thin_of_omitted hj)

end CellChart

/-- A finite compatible cell cover is sufficient, even if its
projections to lower dimensions have not yet been aligned. -/
theorem frontier_of_cells {m : ℕ} {S : Set (RealSpace n)} (A : Fin m → Set (RealSpace n))
    (hc : ∀ i, IsCell (A i)) (hcov : ∀ x, ∃ i, x ∈ A i)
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
    (P : Decomposition X m) (j : Fin N) : Dense (frontier (X j))ᶜ :=
  frontier_of_cells P.part P.cell P.covers (fun i => P.compatible i j)

end

end SharpLN.Presentation
