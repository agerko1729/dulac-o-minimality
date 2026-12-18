module

public import SharpLN.VerticalCells
public import SharpLN.FirstOrder

@[expose] public section

/-!
# Checking the recursive definition of a cylindrical partition

Binyamini, Novikov and Zak, Definitions 1.29 and 1.31.
The collection of projections is a set, so equal projected
cells occur once. A finite endpoint is definable precisely
on its base. In dimension one the cells are points or
nonempty open intervals, including the unbounded cases.
-/

namespace SharpLN.Filtration

open LN Set

set_option autoImplicit false

noncomputable section

variable {n m N : ℕ}

theorem sectionOn_iff {B : Set (RealSpace n)} {f : RealSpace n → ℝ} :
    SectionOn B f ↔ ContinuousOn f B ∧ (univ : Set ℝ).Definable Model.language (sectionGraph B f) := by
  rw [Model.definable_iff]
  rfl

theorem IsCell.above_initial {S : Set (RealSpace (n+1))} (h : IsCell S) :
    IsCell (Fin.init '' S) ∧ Above (Fin.init '' S) S := by
  cases h with
  | graph hb hf =>
    have ha := Above.graph hf
    rw [ha.projection]
    exact ⟨hb,ha⟩
  | between hb hl hu ho =>
    have ha := Above.between hl hu ho
    rw [ha.projection]
    exact ⟨hb,ha⟩

private theorem init_zero (x : ℝ) : Fin.init (fun _ : Fin 1 => x) = (0 : RealSpace 0) :=
  Subsingleton.elim _ _

theorem IsCell.on_line {S : Set (RealSpace 1)} (h : IsCell S) :
    (∃ t, Unary.trace S = {t}) ∨ Unary.OpenInterval (Unary.trace S) := by
  cases h with
  | @graph _ B f hb hf =>
    cases hb
    exact .inl ⟨f 0,by ext; simp [Unary.trace,sectionGraph,init_zero]⟩
  | @between _ B lo hi hb hl hu ho =>
    cases hb
    right
    cases lo <;> cases hi
    · have he : Unary.trace (band univ none none) = univ := by ext; simp [Unary.trace,band]
      rw [he]
      exact .whole
    · rename_i g
      have he : Unary.trace (band univ none (some g)) = Iio (g 0) := by
        ext; simp [Unary.trace,band,init_zero]
      rw [he]
      exact .below _
    · rename_i f
      have he : Unary.trace (band univ (some f) none) = Ioi (f 0) := by
        ext; simp [Unary.trace,band,init_zero]
      rw [he]
      exact .above _
    · rename_i f g
      have he : Unary.trace (band univ (some f) (some g)) = Ioo (f 0) (g 0) := by
        ext; simp [Unary.trace,band,init_zero]
      rw [he]
      exact .bounded (ho f rfl g rfl 0 (mem_univ _))

/-- Finite partition of the whole space by disjoint cells. -/
def CellPartition (S : Set (Set (RealSpace n))) : Prop :=
  S.Finite ∧ (∀ C ∈ S, IsCell C) ∧ (∀ x, ∃ C ∈ S, x ∈ C) ∧
    ∀ C ∈ S, ∀ D ∈ S, C ≠ D → Disjoint C D

/-- At each step the distinct projections are themselves
a cylindrical partition of the whole base. -/
def CylindricalPartition : {n : ℕ} → Set (Set (RealSpace n)) → Prop
  | 0, S => CellPartition S
  | _+1, S => CellPartition S ∧ CylindricalPartition ((fun C => Fin.init '' C) '' S)

private theorem partition_of_front (S : Set (Set (RealSpace n))) (hs : S.Finite)
    (hc : ∀ C ∈ S, IsCell C) (hu : ∀ x, ∃ C ∈ S, x ∈ C)
    (hd : ∀ k (h : k ≤ n), ∀ C ∈ S, ∀ D ∈ S, front h '' C = front h '' D ∨
      Disjoint (front h '' C) (front h '' D)) : CellPartition S := by
  refine ⟨hs,hc,hu,fun C hC D hD hne => ?_⟩
  have hh := hd _ le_rfl C hC D hD
  simp only [show front (le_refl n) = id from rfl,image_id] at hh
  exact hh.resolve_left hne

private theorem recursive_of_front (S : Set (Set (RealSpace n))) (hs : S.Finite)
    (hc : ∀ C ∈ S, IsCell C) (hu : ∀ x, ∃ C ∈ S, x ∈ C)
    (hd : ∀ k (h : k ≤ n), ∀ C ∈ S, ∀ D ∈ S, front h '' C = front h '' D ∨
      Disjoint (front h '' C) (front h '' D)) : CylindricalPartition S := by
  induction n with
  | zero => exact partition_of_front S hs hc hu hd
  | succ n ih =>
    refine ⟨partition_of_front S hs hc hu hd,ih _ (hs.image _) ?_ ?_ ?_⟩
    · rintro _ ⟨C,hC,rfl⟩
      exact (hc _ hC).above_initial.1
    · intro x
      obtain ⟨C,hC,hx⟩ := hu (Fin.snoc x 0)
      exact ⟨_,⟨_,hC,rfl⟩,_,hx,Fin.init_snoc _ _⟩
    rintro k h _ ⟨C,hC,rfl⟩ _ ⟨D,hD,rfl⟩
    simp only [image_image]
    exact hd k (by omega) C hC D hD

theorem Decomposition.recursive {X : Fin N → Set (RealSpace n)} (P : Decomposition X m) :
    CylindricalPartition (range P.part) := by
  refine recursive_of_front _ (finite_range _) ?_ ?_ ?_
  · rintro _ ⟨i,rfl⟩
    exact P.cell i
  · intro x
    obtain ⟨i,hi⟩ := P.covers x
    exact ⟨_,mem_range_self i,hi⟩
  rintro k h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact P.cylindrical k h i j

end

end SharpLN.Filtration
