module

public import PeriodCycles.Homology
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-!
# The order complex of selected faces

Points of a barycentric subdivision have nonnegative
weights summing to one, supported on a chain of faces.
The original relatively open face is identified by the
largest member of this chain.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set unitInterval

namespace Transport

namespace Flags

variable {V : Type} [Fintype V] [PartialOrder V]

abbrev Vector (V : Type) := V → ℝ

def std (V : Type) [Fintype V] : Set (Vector V) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem compact_std (V : Type) [Fintype V] : IsCompact (std V) := by
  have h : std V = range (fun x : Convexity.StdSimplex ℝ V => (x.weights : Vector V)) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    ext x
    simp [std]
  rw [h]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous

def Ordered (x : Vector V) : Prop :=
  ∀ i j, x i ≠ 0 → x j ≠ 0 → i ≤ j ∨ j ≤ i

def Last (x : Vector V) (i : V) : Prop :=
  x i ≠ 0 ∧ ∀ j, x j ≠ 0 → j ≤ i

def inside (D : Set V) : Set (Vector V) :=
  {x | x ∈ std V ∧ Ordered x ∧ ∃ i ∈ D, Last x i}

def core (D : Set V) : Set (Vector V) :=
  {x | x ∈ std V ∧ Ordered x ∧ ∀ i, x i ≠ 0 → i ∈ D}

variable {D E : Set V} {x y : Vector V} {i j : V}

omit [Fintype V] in
theorem Last.unique (hi : Last x i) (hj : Last x j) : i = j := le_antisymm (hj.2 _ hi.1) (hi.2 _ hj.1)

theorem exists_last (hx : x ∈ std V) (ho : Ordered x) : ∃ i, Last x i := by
  classical
  let S : Finset V := Finset.univ.filter fun i => x i ≠ 0
  have hs (i) : i ∈ S ↔ x i ≠ 0 := by simp [S]
  have hn : S.Nonempty := by
    by_contra! h
    have hz (i) : x i = 0 := not_ne_iff.mp (fun hi => by simpa [h] using (hs i).mpr hi)
    simpa [hz] using hx.2
  obtain ⟨i,hi,hm⟩ := S.exists_maximal hn
  refine ⟨i,(hs i).mp hi,fun j hj => ?_⟩
  rcases ho j i hj ((hs i).mp hi) with h | h
  · exact h
  · exact hm ((hs j).mpr hj) h

theorem core_subset (D : Set V) : core D ⊆ inside D := by
  intro x hx
  obtain ⟨i,hi⟩ := exists_last hx.1 hx.2.1
  exact ⟨hx.1,hx.2.1,i,hx.2.2 _ hi.1,hi⟩

theorem inside_mono (h : D ⊆ E) : inside D ⊆ inside E := by
  rintro x ⟨hx,ho,i,hi,hm⟩
  exact ⟨hx,ho,i,h hi,hm⟩

theorem core_mono (h : D ⊆ E) : core D ⊆ core E :=
  fun _ hx => ⟨hx.1,hx.2.1,fun i hi => h (hx.2.2 i hi)⟩

/-- The relative part is closed downwards among the
retained faces. -/
def Lower (D E : Set V) : Prop := ∀ i ∈ D, ∀ j ∈ E, i ≤ j → i ∈ E

theorem core_inside (hl : Lower D E) (hx : x ∈ core D) (he : x ∈ inside E) : x ∈ core E := by
  obtain ⟨j,hj,hm⟩ := he.2.2
  exact ⟨hx.1,hx.2.1,fun i hi => hl _ (hx.2.2 i hi) _ hj (hm.2 i hi)⟩

def keep (D : Set V) (x : Vector V) : Vector V := D.indicator x

def mass (D : Set V) (x : Vector V) := ∑ i, keep D x i

def retract (D : Set V) (x : Vector V) := (mass D x)⁻¹ • keep D x

omit [Fintype V] [PartialOrder V] in
theorem keep_continuous (D : Set V) : Continuous (keep D) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ D
  · simpa [keep,hi] using (continuous_apply i : Continuous (fun x : Vector V => x i))
  · simp [keep,hi,continuous_const]

omit [PartialOrder V] in
theorem mass_continuous (D : Set V) : Continuous (mass D) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).comp (keep_continuous D))

omit [PartialOrder V] in
theorem keep_nonneg (hx : x ∈ std V) (D : Set V) (i : V) : 0 ≤ keep D x i := by
  by_cases h : i ∈ D <;> simp [keep,h,hx.1 i]

theorem mass_pos (h : x ∈ inside D) : 0 < mass D x := by
  obtain ⟨hx,_,i,hi,hm⟩ := h
  refine Finset.sum_pos' (fun j _ => keep_nonneg hx D j) ⟨i,Finset.mem_univ _,?_⟩
  rw [keep,indicator_of_mem hi]
  exact lt_of_le_of_ne (hx.1 i) hm.1.symm

theorem retract_continuous (D : Set V) : ContinuousOn (retract D) (inside D) :=
  ((mass_continuous D).continuousOn.inv₀ (fun _ hx => (mass_pos hx).ne')).smul
    (keep_continuous D).continuousOn

theorem retract_ne (hx : x ∈ inside D) (i : V) :
    retract D x i ≠ 0 ↔ i ∈ D ∧ x i ≠ 0 := by
  by_cases h : i ∈ D <;> simp [retract,keep,h,(mass_pos hx).ne']

theorem retract_mem (hx : x ∈ inside D) : retract D x ∈ core D := by
  have h := retract_ne hx
  refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr (mass_pos hx).le) (keep_nonneg hx.1 D i),?_⟩,
    fun i j hi hj => hx.2.1 i j ((h i).mp hi).2 ((h j).mp hj).2,fun i hi => ((h i).mp hi).1⟩
  simp only [retract,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact inv_mul_cancel₀ (mass_pos hx).ne'

theorem retract_fixed (hx : x ∈ core D) : retract D x = x := by
  have h : keep D x = x := by
    ext i
    by_cases hi : i ∈ D
    · simp [keep,hi]
    · simp [keep,hi,not_ne_iff.mp (mt (hx.2.2 i) hi)]
  simp [retract,mass,h,hx.1.2]

theorem retract_last (hx : x ∈ inside D) (hi : Last x i) : Last (retract D x) i := by
  obtain ⟨j,hj,hm⟩ := hx.2.2
  rw [← hi.unique hm] at hj
  exact ⟨(retract_ne hx i).mpr ⟨hj,hi.1⟩,fun k hk => hi.2 _ ((retract_ne hx k).mp hk).2⟩

end Flags

end Transport

end SharpPeriods.Cycles
