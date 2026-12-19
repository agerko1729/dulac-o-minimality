module

public import SharpLN.RecursiveCylinders
public import SharpLN.CoordinateArguments
public import SharpLN.PrimitivePolynomial

@[expose] public section

/-!
# Matching the sharp cell and effectivity conventions

For a nonempty family its format automatically bounds its
arity. With this arity condition the bound extends even to
the empty family. Projected partitions are cylindrical in
the recursive sense of Binyamini, Novikov and Zak.
-/

namespace SharpLN.Model.SharpFiltration

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {E U : ℕ → ℕ} (h : SharpFiltration A E U)
variable {n N F D : ℕ}

private theorem space_cell (n : ℕ) : IsCell (univ : Set (RealSpace n)) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    have he : band (univ : Set (RealSpace n)) none none = univ := by ext; simp [band]
    rw [← he]
    exact .between ih (by simp) (by simp) (by simp)

private def empty_family (X : Fin 0 → Set (RealSpace n)) : Decomposition X 1 where
  part _ := univ
  cell _ := space_cell _
  connected _ := isConnected_univ
  covers x := ⟨0,mem_univ x⟩
  separate i j hn := (hn (Subsingleton.elim i j)).elim
  cylindrical _ _ _ _ := Or.inl rfl
  compatible _ j := j.elim0

include h

private theorem space_cost (n : ℕ) : A n univ n 0 := by
  have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
  simpa [he] using h.polynomial n 0

theorem cell_format_ge (F : ℕ) : F ≤ U F := by
  obtain ⟨_,_,P,hp⟩ := h.cells F 1 F 0 (fun _ => univ) (by omega) (fun _ => space_cost h _)
  obtain ⟨i,_⟩ := P.covers 0
  exact h.arity _ _ _ _ (hp i)

theorem polynomial_code : Primrec (boundPolyCode ∘ E) := primitive_polynomial h.primitiveE

theorem polynomial_components {X : Set (RealSpace n)} (hx : A n X F D) :
    b₀ X ≤ (↑((boundPoly (E F)).eval D) : ℕ∞) := by
  rw [boundPoly_eval]
  exact h.components _ _ _ _ hx

/-- The format of the ambient space is needed explicitly only
for an empty family. Projection preserves the pair of each cell. -/
theorem recursive_cells (X : Fin N → Set (RealSpace n))
    (ha : N = 0 → n ≤ F) (hx : ∀ i, A n (X i) F D) :
    ∃ m ≤ (boundPoly (E F)).eval (N+D), ∃ P : Decomposition X m,
      CylindricalPartition (range P.part) ∧
      (∀ i, A n (P.part i) (U F) ((boundPoly (E F)).eval D)) ∧
      ∀ k (hk : k ≤ n) i, A k (front hk '' P.part i) (U F) ((boundPoly (E F)).eval D) := by
  simp only [boundPoly_eval]
  have hd : ∃ m ≤ (N+D+2)^E F, ∃ P : Decomposition X m,
      ∀ i, A n (P.part i) (U F) ((D+2)^E F) := by
    by_cases hz : N = 0
    · subst N
      have hf := (ha rfl).trans (h.cell_format_ge F)
      exact ⟨1,Nat.one_le_pow _ _ (by omega),empty_family X,
        fun _ => h.monotone _ _ _ _ _ _ (space_cost h _) hf (Nat.zero_le _)⟩
    exact h.cells _ _ _ _ X (by omega) hx
  obtain ⟨m,hm,P,hp⟩ := hd
  exact ⟨m,hm,P,P.recursive,hp,fun _ hk i => h.initial_coordinates (hp i) hk⟩

end

end SharpLN.Model.SharpFiltration
