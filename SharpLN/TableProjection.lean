module

public import SharpLN.CompactTables
public import SharpLN.PresentationCosts

@[expose] public section

/-!
# Geometric input to the logical operations (§§8 and 9.1)

For the component and projection bounds a compatible finite
cover by connected pieces with controlled bases suffices. Neither
disjointness, full cylindrical compatibility nor definability of
the pieces in the original structure is needed. The construction
of such a cover in higher dimensions is a separate geometric task.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n m F D N : ℕ} {A : Assignment} {g : ℝ → ℝ} {U V : ℕ → ℕ}

/-- The compatibility condition refers to individual compact
inputs, with free coordinates ranging over the original space. -/
structure TableCover (A : Assignment) (g : ℝ → ℝ) (s : Finset (Compact (n+1)))
    (m F D : ℕ) where
  part : Fin m → Set (RealSpace (n+1))
  covers : ∀ x, ∃ i, x ∈ part i
  preconnected : ∀ i, IsPreconnected (part i)
  compatible : ∀ i K, K ∈ s → ∀ x ∈ part i, ∀ y ∈ part i, mapped g x ∈ K ↔ mapped g y ∈ K
  bases : ∀ i, table g A n (Fin.init '' part i) F D

/-- Both bounds may depend polynomially on the total input budget.
This condition does not assert sharp bounds for individual cells. -/
def CoverBounds (A : Assignment) (g : ℝ → ℝ) (U V : ℕ → ℕ) : Prop :=
  ∀ n F D, n+1 ≤ F → ∀ s : Finset (Compact (n+1)), s.card ≤ D →
    (∀ K ∈ s, K ∈ family A (n+1) F D) →
    ∃ m ≤ (D+2)^V F, Nonempty (TableCover A g s m (U F) ((D+2)^V F))

theorem CoverBounds.components (hb : CoverBounds A g U V)
    {X : Set (RealSpace n)} (h : table g A n X F D) :
    b₀ X ≤ (↑((D+2)^V F) : ℕ∞) := by
  cases n with
  | zero =>
    have hc : b₀ X ≤ (1 : ℕ) :=
      components_of_cover (fun _ : Fin 1 => X) (fun _ => (show X.Subsingleton from Set.subsingleton_of_subsingleton).isPreconnected)
        (fun x hx => ⟨0, hx, subset_rfl⟩)
    exact hc.trans (by exact_mod_cast Nat.one_le_pow (V F) (D+2) (by omega))
  | succ n =>
    obtain ⟨hn, s, hs, hK, he⟩ := h
    obtain ⟨m, hm, ⟨C⟩⟩ := hb n F D hn s hs hK
    have hc : b₀ X ≤ m := by
      apply components_of_cover C.part C.preconnected
      intro x hx
      obtain ⟨i, hi⟩ := C.covers x
      exact ⟨i, hi, fun y hy => (he x y (fun K hK => C.compatible i K hK x hi y hy)).mp hx⟩
    exact hc.trans (by exact_mod_cast hm)

/-- Projection uses a truth table over the bases, without
repeatedly distributing intersections over unions. -/
theorem CoverBounds.projection (hb : CoverBounds A g U V)
    {X : Set (RealSpace (n+1))} (h : table g A (n+1) X F D) :
    table g A n (Fin.init '' X) (U F) ((D+2)^(V F+V F)) := by
  obtain ⟨hn, s, hs, hK, he⟩ := h
  obtain ⟨m, hm, ⟨C⟩⟩ := hb n F D hn s hs hK
  let f (i : Fin m) := Fin.init '' C.part i
  have ht : Depends (Fin.init '' X) (List.ofFn f) := by
    have hh (x y : RealSpace n) (hd : ∀ i, x ∈ f i → y ∈ f i) :
        x ∈ Fin.init '' X → y ∈ Fin.init '' X := by
      rintro ⟨z, hz, hzx⟩
      obtain ⟨i, hi⟩ := C.covers z
      obtain ⟨w, hw, hwy⟩ := hd i ⟨z, hi, hzx⟩
      exact ⟨w, (he z w fun K hK => C.compatible i K hK z hi w hw).mp hz, hwy⟩
    intro x y hxy
    have h' (i : Fin m) := hxy _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact ⟨hh x y (fun i => (h' i).mp), hh y x (fun i => (h' i).mpr)⟩
  obtain ⟨i, _⟩ := C.covers 0
  have hh := table_boolean (g := g) (A := A) (D := (D+2)^V F) (List.ofFn f) (C.bases i).1 ht (by
    intro Y hY
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hY
    exact C.bases j)
  refine table_mono hh le_rfl ?_
  rw [List.length_ofFn, pow_add]
  exact Nat.mul_le_mul_right _ hm

theorem CoverBounds.transfer (hb : CoverBounds A g U V) (hv : Primrec V) (hm : Monotone V) :
    ComponentBound (table g A) :=
  ⟨V, hv, hm, fun _ _ _ _ h => hb.components h⟩

end

end SharpLN.Presentation
