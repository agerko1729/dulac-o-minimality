module

public import SharpLN.Filtration
import Mathlib.Tactic.Linarith

/-!
# Cylindrical cells and the component bound

The ambient spaces use the coordinate order of last-coordinate projection.
A missing lower or upper wall means minus or plus infinity, respectively.
The same family of cells must be compatible with every input set.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN Set

/-- A finite cover by preconnected sets bounds the number of components,
even with overlaps, repetitions and empty sets. -/
theorem components_of_cover {T : Type*} [TopologicalSpace T] {S : Set T}
    {m : ℕ} (C : Fin m → Set T) (hc : ∀ i, IsPreconnected (C i))
    (h : ∀ t ∈ S, ∃ i, t ∈ C i ∧ C i ⊆ S) :
    ENat.card (ConnectedComponents S) ≤ m := by
  choose repr hrepr using (ConnectedComponents.surjective_coe (α := S))
  choose idx hin hsub using fun j => h (repr j) (repr j).property
  have hi : Function.Injective idx := by
    intro i j heq
    have hm : (repr i : T) ∈ connectedComponentIn S (repr j) :=
      (hc (idx j)).subset_connectedComponentIn (hin j) (hsub j) (heq ▸ hin i)
    rw [connectedComponentIn_eq_image (repr j).property] at hm
    obtain ⟨y, hy, he⟩ := hm
    have : y = repr i := Subtype.ext he
    subst y
    rw [← hrepr i, ← hrepr j]
    exact ConnectedComponents.coe_eq_coe'.mpr hy
  simpa using ENat.card_le_card_of_injective hi

variable {n : ℕ}

def sectionGraph (B : Set (RealSpace n)) (f : RealSpace n → ℝ) :
    Set (RealSpace (n+1)) :=
  {y | Fin.init y ∈ B ∧ y (Fin.last n) = f (Fin.init y)}

abbrev Wall (n : ℕ) := Option (RealSpace n → ℝ)

def band (B : Set (RealSpace n)) (lo hi : Wall n) : Set (RealSpace (n+1)) :=
  {y | Fin.init y ∈ B ∧
    (∀ f ∈ lo, f (Fin.init y) < y (Fin.last n)) ∧
    (∀ g ∈ hi, y (Fin.last n) < g (Fin.init y))}

def SectionOn (B : Set (RealSpace n)) (f : RealSpace n → ℝ) : Prop :=
  ContinuousOn f B ∧ Definable (sectionGraph B f)

/-- Geometric shape of a definable cell, using extensions of the
finite walls off the base only to simplify their types. -/
inductive IsCell : {n : ℕ} → Set (RealSpace n) → Prop where
  | start : IsCell (univ : Set (RealSpace 0))
  | graph {n : ℕ} {B : Set (RealSpace n)} {f : RealSpace n → ℝ} :
      IsCell B → SectionOn B f → IsCell (sectionGraph B f)
  | between {n : ℕ} {B : Set (RealSpace n)} {lo hi : Wall n} :
      IsCell B → (∀ f ∈ lo, SectionOn B f) → (∀ g ∈ hi, SectionOn B g) →
      (∀ f ∈ lo, ∀ g ∈ hi, ∀ x ∈ B, f x < g x) → IsCell (band B lo hi)

def front {k : ℕ} (h : k ≤ n) (x : RealSpace n) : RealSpace k :=
  fun i => x (Fin.castLE h i)

/-- A finite cylindrical partition of the whole space. Equal or
disjoint projections are required in *every* lower dimension. -/
structure Decomposition {N : ℕ} (X : Fin N → Set (RealSpace n)) (m : ℕ) where
  part : Fin m → Set (RealSpace n)
  cell : ∀ i, IsCell (part i)
  connected : ∀ i, IsConnected (part i)
  covers : ∀ x, ∃ i, x ∈ part i
  separate : ∀ i j, i ≠ j → Disjoint (part i) (part j)
  cylindrical : ∀ k (h : k ≤ n) i j,
    front h '' part i = front h '' part j ∨ Disjoint (front h '' part i) (front h '' part j)
  compatible : ∀ i j, part i ⊆ X j ∨ Disjoint (part i) (X j)

theorem Decomposition.components {N m : ℕ} {X : Fin N → Set (RealSpace n)}
    (P : Decomposition X m) (j : Fin N) : b₀ (X j) ≤ m := by
  apply components_of_cover P.part (fun i => (P.connected i).2)
  intro x hx
  obtain ⟨i, hi⟩ := P.covers x
  rcases P.compatible i j with hs | hd
  · exact ⟨i, hi, hs⟩
  · exact (Set.disjoint_left.mp hd hi hx).elim

/-- Family size enters only the number of cells, never the cost of
an individual cell. -/
def CellBounds (A : Assignment) (E U : ℕ → ℕ) : Prop :=
  ∀ n N F D (X : Fin N → Set (RealSpace n)), 0 < N → (∀ i, A n (X i) F D) →
    ∃ m ≤ (N+D+2)^E F, ∃ P : Decomposition X m,
      ∀ i, A n (P.part i) (U F) ((D+2)^E F)

theorem CellBounds.components {A : Assignment} {E U : ℕ → ℕ}
    (hc : CellBounds A E U) {X : Set (RealSpace n)} {F D : ℕ}
    (hx : A n X F D) : b₀ X ≤ (↑((D+2)^(2*E F)) : ℕ∞) := by
  obtain ⟨m, hm, P, _⟩ := hc n 1 F D (fun _ => X) (by decide) (fun _ => hx)
  have hb : 1+D+2 ≤ (D+2)^2 := by nlinarith
  have hh : m ≤ (D+2)^(2*E F) := by
    rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left hb _)
  exact (P.components 0).trans (by exact_mod_cast hh)

end SharpLN.Filtration
