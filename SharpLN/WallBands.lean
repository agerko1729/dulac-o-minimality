module

public import SharpLN.BandCosts
public import SharpLN.VerticalLabelCosts

@[expose] public section

/-!
# The bands of an ordered stack of sections (§9.3)

Cut at the number of heights strictly below a point.
The cut is unique off the walls and includes both
unbounded outer sectors. This also works for no walls.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k F D : ℕ} {B : Set (RealSpace n)}
variable {f : Fin k → RealSpace n → ℝ}

def lowerWall (f : Fin k → RealSpace n → ℝ) (m : Fin (k+1)) : Wall n :=
  if h : 0 < m.val then some (f ⟨m.val-1,by omega⟩) else none

def upperWall (f : Fin k → RealSpace n → ℝ) (m : Fin (k+1)) : Wall n :=
  if h : m.val < k then some (f ⟨m.val,h⟩) else none

def sector (B : Set (RealSpace n)) (f : Fin k → RealSpace n → ℝ) (m : Fin (k+1)) :=
  band B (lowerWall f m) (upperWall f m)

private theorem lower_mem {g : RealSpace n → ℝ} {m : Fin (k+1)} (h : g ∈ lowerWall f m) :
    ∃ i, i.val+1 = m.val ∧ g = f i := by
  unfold lowerWall at h
  split at h
  · rename_i hm
    refine ⟨⟨m.val-1,by omega⟩,by change m.val-1+1 = m.val; omega,?_⟩
    exact Option.some.inj h.symm
  · cases h

private theorem upper_mem {g : RealSpace n → ℝ} {m : Fin (k+1)} (h : g ∈ upperWall f m) :
    ∃ i, i.val = m.val ∧ g = f i := by
  unfold upperWall at h
  split at h
  · rename_i hm
    exact ⟨⟨m.val,hm⟩,rfl,Option.some.inj h.symm⟩
  · cases h

theorem sector_above (h : ∀ i, SectionOn B (f i))
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (m : Fin (k+1)) : Above B (sector B f m) := by
  apply Above.between
  · intro g hg
    obtain ⟨i,_,rfl⟩ := lower_mem hg
    exact h i
  · intro g hg
    obtain ⟨i,_,rfl⟩ := upper_mem hg
    exact h i
  · intro g hg g' hg' x hx
    obtain ⟨i,hi,rfl⟩ := lower_mem hg
    obtain ⟨j,hj,rfl⟩ := upper_mem hg'
    exact ho x hx (by omega)

theorem sector_cost {A : Assignment} (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) (m : Fin (k+1)) :
    Cost A (n+1) (sector B f m) (F+n+3) (2*(D+5)) := by
  refine band_cost hn hB ?_ ?_
  · intro g hg
    obtain ⟨i,_,rfl⟩ := lower_mem hg
    exact hf i
  · intro g hg
    obtain ⟨i,_,rfl⟩ := upper_mem hg
    exact hf i

theorem sector_iff {z : RealSpace (n+1)} (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (m : Fin (k+1)) :
    z ∈ sector B f m ↔ Fin.init z ∈ B ∧
      (∀ i : Fin k, i.val < m.val → f i (Fin.init z) < z (Fin.last n)) ∧
      ∀ i : Fin k, m.val ≤ i.val → z (Fin.last n) < f i (Fin.init z) := by
  constructor
  · intro hz
    have ht := (ho _ hz.1).monotone
    refine ⟨hz.1,fun i hi => ?_,fun i hi => ?_⟩
    · let j : Fin k := ⟨m.val-1,by omega⟩
      have hj : f j ∈ lowerWall f m := by simp [lowerWall,show 0 < m.val by omega,j]
      exact (ht (show i ≤ j by change i.val ≤ m.val-1; omega)).trans_lt (hz.2.1 _ hj)
    · let j : Fin k := ⟨m.val,by omega⟩
      have hj : f j ∈ upperWall f m := by simp [upperWall,show m.val < k by omega,j]
      exact (hz.2.2 _ hj).trans_le (ht (show j ≤ i from hi))
  · rintro ⟨hx,hl,hu⟩
    refine ⟨hx,fun g hg => ?_,fun g hg => ?_⟩
    · obtain ⟨i,hi,rfl⟩ := lower_mem hg
      exact hl i (by omega)
    · obtain ⟨i,hi,rfl⟩ := upper_mem hg
      exact hu i (by omega)

abbrev StackIndex (k : ℕ) := Fin k ⊕ Fin (k+1)

def stack (B : Set (RealSpace n)) (f : Fin k → RealSpace n → ℝ) :
    StackIndex k → Set (RealSpace (n+1)) :=
  Sum.elim (fun i => sectionGraph B (f i)) (sector B f)

theorem stack_above (h : ∀ i, SectionOn B (f i))
    (ho : ∀ x ∈ B, StrictMono (fun i => f i x)) (i : StackIndex k) : Above B (stack B f i) := by
  cases i with
  | inl i => exact .graph (h i)
  | inr i => exact sector_above h ho i

theorem stack_cost {A : Assignment} (hn : n+1 ≤ F) (hB : Cost A n B F D)
    (hf : ∀ i, Cost A (n+1) (sectionGraph B (f i)) F D) (i : StackIndex k) :
    Cost A (n+1) (stack B f i) (F+n+3) (2*(D+5)) := by
  cases i with
  | inl i => exact (hf i).enlarge (by omega) (by omega)
  | inr i => exact sector_cost hn hB hf i

theorem stack_covers (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (z : RealSpace (n+1)) (hz : Fin.init z ∈ B) : ∃ i, z ∈ stack B f i := by
  classical
  let a := fun i => f i (Fin.init z)
  let t := z (Fin.last n)
  by_cases he : ∃ i, t = a i
  · obtain ⟨i,he⟩ := he
    exact ⟨.inl i,hz,he⟩
  have hlt (i) (h : ¬ a i < t) : t < a i :=
    lt_of_le_of_ne (le_of_not_gt h) (fun hi => he ⟨i,hi⟩)
  let L := Finset.univ.filter (fun i => a i < t)
  have hL (i) : i ∈ L ↔ a i < t := by simp [L]
  by_cases hn : L.Nonempty
  · let j := L.max' hn
    refine ⟨.inr j.succ,(sector_iff ho _).mpr ⟨hz,fun i hi => ?_,fun i hi => ?_⟩⟩
    · have hh : i ≤ j := by change i.val < j.val+1 at hi; omega
      exact ((ho _ hz).monotone hh).trans_lt ((hL j).mp (L.max'_mem hn))
    · refine hlt i fun hh => ?_
      have hj : i ≤ j := L.le_max' i ((hL i).mpr hh)
      change j.val+1 ≤ i.val at hi
      omega
  · exact ⟨.inr 0,(sector_iff ho _).mpr ⟨hz,fun i hi => by simp at hi,
      fun i _ => hlt i (fun h => hn ⟨i,(hL i).mpr h⟩)⟩⟩

theorem sector_misses (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    (m : Fin (k+1)) (i : Fin k) : Disjoint (sector B f m) (sectionGraph B (f i)) := by
  refine Set.disjoint_left.mpr fun z hz hi => ?_
  obtain ⟨_,hl,hu⟩ := (sector_iff ho m).mp hz
  rcases lt_or_ge i.val m.val with hh | hh
  · exact (hl i hh).ne hi.2.symm
  · exact (hu i hh).ne hi.2

theorem stack_unique (ho : ∀ x ∈ B, StrictMono (fun i => f i x))
    {z : RealSpace (n+1)} {i j : StackIndex k} (hi : z ∈ stack B f i) (hj : z ∈ stack B f j) :
    i = j := by
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg Sum.inl ((ho _ hi.1).injective (hi.2.symm.trans hj.2))
  · exact (Set.disjoint_left.mp (sector_misses ho j i) hj hi).elim
  · exact (Set.disjoint_left.mp (sector_misses ho i j) hi hj).elim
  · have hlt (a b : Fin (k+1)) (ha : z ∈ sector B f a) (hb : z ∈ sector B f b) : ¬ a < b := by
      intro hh
      let u : Fin k := ⟨a.val,by omega⟩
      exact (((sector_iff ho _).mp ha).2.2 u le_rfl).not_gt (((sector_iff ho _).mp hb).2.1 u hh)
    exact congrArg Sum.inr (le_antisymm (le_of_not_gt (hlt j i hj hi)) (le_of_not_gt (hlt i j hi hj)))

end

end SharpLN.Presentation
