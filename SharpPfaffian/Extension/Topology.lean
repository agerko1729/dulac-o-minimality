module

public import SharpPfaffian.Extension.Sharp

@[expose] public section

/-!
# Locally closed cells and the dense open locus

A cell is closed above its open coordinate image. In a finite
partition the union of the open cells is dense. Both facts also
apply to the projected cells of the partition.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {n N m : ℕ} {S : Set (RealSpace n)} {X : Fin N → Set (RealSpace n)}

theorem chart_locallyClosed {k : ℕ} (c : CellChart S k) : IsLocallyClosed S := by
  refine ⟨project c.index ⁻¹' (project c.index '' S), closure S,
    c.open_image.preimage (continuous_project _), isClosed_closure, ?_⟩
  exact Subset.antisymm (fun _ hx => ⟨mem_image_of_mem _ hx, subset_closure hx⟩)
    (fun _ hx => c.over_image hx.2 hx.1)

theorem CellShape.locallyClosed (h : CellShape S) : IsLocallyClosed S := by
  obtain ⟨_, _, ⟨c⟩⟩ := cell_chart h
  exact chart_locallyClosed c

theorem CellShape.thin (h : CellShape S) (hn : ¬ IsOpen S) : Dense (closure S)ᶜ := by
  obtain ⟨_, _, ⟨c⟩⟩ := cell_chart h
  exact c.open_or_thin.resolve_left hn

theorem avoid_thin {ι : Type*} [Finite ι] (T : ι → Set (RealSpace n))
    (ht : ∀ i, CellShape (T i)) : Dense {x | ∀ i, x ∈ T i → IsOpen (T i)} := by
  let I := {i : ι // ¬ IsOpen (T i)}
  have hd (i : I) := (ht i.val).thin i.property
  apply (dense_iInter_of_isOpen (fun i : I => isClosed_closure.isOpen_compl) hd).mono
  intro x hx i hi
  by_contra h
  exact mem_iInter.mp hx (⟨i, h⟩ : I) (subset_closure hi)

theorem Partition.open_dense (P : Partition X m) :
    Dense {x | ∃ i, x ∈ P.part i ∧ IsOpen (P.part i)} := by
  apply (avoid_thin P.part P.cell).mono
  intro x hx
  obtain ⟨i, hi⟩ := P.covers x
  exact ⟨i, hi, hx i hi⟩

variable {L A : Assignment} {H : ℕ → ℕ}

theorem Sharp.frontier (h : Sharp L A H) (hs : Expressible A S) : Dense (frontier S)ᶜ := by
  obtain ⟨F, D, hx⟩ := hs
  obtain ⟨_, _, P, _⟩ := h.cells n 1 F D (fun _ => S) (by decide) (fun _ => hx)
  exact frontier_of_decomposition P 0

theorem Sharp.interior_dense (h : Sharp L A H) (hs : Expressible A S) (hd : Dense S) :
    Dense (interior S) := by
  have ht := h.frontier hs
  change Dense (closure S \ interior S)ᶜ at ht
  rw [hd.closure_eq] at ht
  apply ht.mono
  intro x hx
  by_contra hy
  exact hx ⟨mem_univ x, hy⟩

end SharpLN.Extension
