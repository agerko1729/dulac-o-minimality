module

public import SharpLN.PresentationDepth

@[expose] public section

/-!
# Definability through arbitrary Boolean combinations (§9)

The number of gates in a Boolean block is unbounded. For the
qualitative definability claim one may disjoin all occurring truth
patterns. Presentation costs are bounded independently.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n m : ℕ} {X Y : Set (RealSpace n)}

private theorem define_compl (hx : Definable X) : Definable Xᶜ := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.compl⟩

private theorem define_inter (hx : Definable X) (hy : Definable Y) : Definable (X ∩ Y) := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.inter hy⟩

private theorem define_union (hx : Definable X) (hy : Definable Y) : Definable (X ∪ Y) := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨_, _, hy⟩ := hy
  exact ⟨_, _, hx.union hy⟩

theorem Coord.definable {Y : Set (RealSpace m)} (h : Coord X Y) (hx : Definable X) :
    Definable Y := by
  obtain ⟨_, _, hx⟩ := hx
  cases h with
  | first => exact ⟨_, _, hx.first⟩
  | last => exact ⟨_, _, hx.last⟩
  | project => exact ⟨_, _, hx.project⟩

theorem Depends.definable {l : List (Set (RealSpace n))} (h : Depends X l)
    (hl : ∀ Y ∈ l, Definable Y) : Definable X := by
  induction l generalizing X with
  | nil =>
    have hu : Definable (univ : Set (RealSpace n)) := by
      have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
      rw [← he]
      exact ⟨_, _, Cost.poly _⟩
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simpa using define_compl hu
    · have he : X = univ := eq_univ_of_forall fun y => (h x y (by simp)).mp hx
      rwa [he]
  | cons Y l ih =>
    let fiber (B : Set (RealSpace n)) :=
      {y | ∃ x ∈ X, x ∈ B ∧ ∀ Z ∈ l, x ∈ Z ↔ y ∈ Z}
    have hd (B : Set (RealSpace n)) : Definable (fiber B) := by
      refine ih ?_ (fun Z hz => hl _ (List.mem_cons_of_mem _ hz))
      intro x y he
      constructor
      · rintro ⟨z, hz, hb, hf⟩
        exact ⟨z, hz, hb, fun W hw => (hf W hw).trans (he W hw)⟩
      · rintro ⟨z, hz, hb, hf⟩
        exact ⟨z, hz, hb, fun W hw => (hf W hw).trans (he W hw).symm⟩
    have he : X = (Y ∩ fiber Y) ∪ (Yᶜ ∩ fiber Yᶜ) := by
      ext x
      constructor
      · intro hx
        by_cases hy : x ∈ Y
        · exact Or.inl ⟨hy, x, hx, hy, fun _ _ => Iff.rfl⟩
        · exact Or.inr ⟨hy, x, hx, hy, fun _ _ => Iff.rfl⟩
      · have hh (y : RealSpace n) (hy : y ∈ X) (hY : y ∈ Y ↔ x ∈ Y)
            (hZ : ∀ Z ∈ l, y ∈ Z ↔ x ∈ Z) : x ∈ X := by
          apply (h y x ?_).mp hy
          intro T hT
          rcases List.mem_cons.mp hT with rfl | ht
          · exact hY
          · exact hZ _ ht
        rintro (⟨hx, y, hy, hy', ht⟩ | ⟨hx, y, hy, hy', ht⟩)
        · exact hh y hy (iff_of_true hy' hx) ht
        · exact hh y hy (iff_of_false hy' hx) ht
    rw [he]
    have hY := hl Y (List.mem_cons_self ..)
    exact define_union (define_inter hY (hd _)) (define_inter (define_compl hY) (hd _))

end

end SharpLN.Presentation
