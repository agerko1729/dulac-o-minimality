module

public import SharpLN.CoverCriterion
public import SharpLN.CellCharts

@[expose] public section

/-!
# Selection of components from a table (§§9.1–9.3)

Apply a compatible cover before projection. Each projected
piece is preconnected, so a union of components is a truth
table over the projected pieces. Adding a dummy coordinate
gives the same result for sets already in the target space.
No definability is needed here.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {A : Assignment} {g : ℝ → ℝ} {U V : ℕ → ℕ}
variable {R : Blocks} {Y X : Set (RealSpace n)}

/-- A subset containing the entire component of each of its
points in the ambient set. -/
def ComponentSelection {T : Type*} [TopologicalSpace T] (X Y : Set T) : Prop :=
  Y ⊆ X ∧ ∀ y ∈ Y, connectedComponentIn X y ⊆ Y

theorem CoverBounds.select_projected (hb : CoverBounds A g U V)
    {W : Set (RealSpace (n+1))} (h : table g A (n+1) W F D)
    (hsat : ComponentSelection (Fin.init '' W) Y) :
    table g A n Y (U F) ((D+2)^(V F+V F)) := by
  obtain ⟨hn, s, hs, hK, he⟩ := h
  obtain ⟨m, hm, ⟨C⟩⟩ := hb n F D hn s hs hK
  let f (i : Fin m) := Fin.init '' C.part i
  have ht : Depends Y (List.ofFn f) := by
    have hh (x y : RealSpace n) (hd : ∀ i, x ∈ f i → y ∈ f i) (hx : x ∈ Y) : y ∈ Y := by
      obtain ⟨z, hz, hzx⟩ := hsat.1 hx
      obtain ⟨i, hi⟩ := C.covers z
      have hx' : x ∈ f i := ⟨z, hi, hzx⟩
      have hsub : C.part i ⊆ W :=
        fun w hw => (he z w fun K hK => C.compatible i K hK z hi w hw).mp hz
      have hp : IsPreconnected (f i) :=
        (C.preconnected i).image _ CellChart.init_cont.continuousOn
      exact hsat.2 _ hx (hp.subset_connectedComponentIn hx' (image_mono hsub) (hd i hx'))
    intro x y hxy
    have h' (i : Fin m) := hxy _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact ⟨hh x y (fun i => (h' i).mp), hh y x (fun i => (h' i).mpr)⟩
  obtain ⟨i, _⟩ := C.covers 0
  have hh := table_boolean (g := g) (A := A) (D := (D+2)^V F) (List.ofFn f) (C.bases i).1 ht (by
    intro Z hZ
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hZ
    exact C.bases j)
  refine table_mono hh le_rfl ?_
  rw [List.length_ofFn, pow_add]
  exact Nat.mul_le_mul_right _ hm

def selectionFormat (U : ℕ → ℕ) (F : ℕ) := U (F+1+(F+1))

def selectionExponent (V : ℕ → ℕ) (F : ℕ) := 120 * V (F+1+(F+1))

theorem CoverBounds.select (hb : CoverBounds (sources R) compress U V)
    (h : table compress (sources R) n X F D) (hs : ComponentSelection X Y) :
    table compress (sources R) n Y (selectionFormat U F) ((D+2)^selectionExponent V F) := by
  let G := F+1+(F+1)
  have hn := h.1
  have hc := table_last (table_mono h (Nat.le_add_right F 1) le_rfl) (by omega)
  have he : (Fin.init : RealSpace (n+1) → RealSpace n) '' (Fin.init ⁻¹' X) = X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hx
      exact ⟨Fin.snoc x 0, by simpa using hx, Fin.init_snoc _ _⟩
  have ht := hb.select_projected hc (he.symm ▸ hs)
  refine table_mono ht le_rfl ?_
  have hd : cylinderDegree D + 2 ≤ (D+2)^60 := by
    have hp := cylinder_degree D
    have h1 : 1 ≤ (D+2)^57 := Nat.one_le_pow _ _ (by omega)
    have h2 : 3 ≤ (D+2)^3 := by
      have hh := Nat.pow_le_pow_left (show 2 ≤ D+2 by omega) 3
      omega
    have hh := Nat.mul_le_mul_left ((D+2)^57) h2
    rw [← pow_add] at hh
    change (D+2)^57 * 3 ≤ (D+2)^60 at hh
    omega
  have hp : 60 * (V G + V G) = selectionExponent V F := by unfold G selectionExponent; omega
  rw [← hp, pow_mul]
  exact Nat.pow_le_pow_left hd _

end

end SharpLN.Presentation
