module

public import PeriodCycles.Flags

@[expose] public section

/-!
# Affine identification of the barycentric subdivision

A nonnegative vector on a chain of nonempty faces maps
to their weighted sum of barycenters. The last face is
exactly the support, and its coefficient is recovered
from the least positive coordinate on that support.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set

namespace Transport

namespace Flags

open scoped Classical

abbrev Face (V : Type) := {F : Finset V // F.Nonempty}

variable {V : Type} [Fintype V] {x : Vector (Face V)} {y : Vector V}

def support (y : Vector V) : Finset V := Finset.univ.filter fun i => y i ≠ 0

@[simp] theorem mem_support (i : V) : i ∈ support y ↔ y i ≠ 0 := by simp [support]

theorem support_nonempty (h : y ≠ 0) : (support y).Nonempty := by
  contrapose! h
  ext i
  exact not_ne_iff.mp (fun hn => by simpa [h] using (mem_support _).mpr hn)

theorem last_of_ne_zero [PartialOrder V] (ho : Ordered y) (hy : y ≠ 0) : ∃ i, Last y i := by
  obtain ⟨i,hi,hm⟩ := (support y).exists_maximal (support_nonempty hy)
  refine ⟨i,(mem_support _).mp hi,fun j hj => ?_⟩
  exact (ho j i hj ((mem_support _).mp hi)).elim id (fun h => hm ((mem_support _).mpr hj) h)

def center (F : Face V) : Vector V := fun i => if i ∈ F.val then (F.val.card : ℝ)⁻¹ else 0

omit [Fintype V] in
theorem card_pos (F : Face V) : 0 < (F.val.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr F.property)

theorem center_std (F : Face V) : center F ∈ std V := by
  constructor
  · intro i; unfold center; split <;> positivity
  · simp [center,(card_pos F).ne']

def blend (x : Vector (Face V)) : Vector V := ∑ F, x F • center F

theorem blend_apply (x : Vector (Face V)) (i : V) : blend x i = ∑ F, x F * center F i := by
  simp [blend]

theorem blend_sum (x : Vector (Face V)) : (∑ i, blend x i) = ∑ F, x F := by
  simp_rw [blend_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,(center_std _).2,mul_one]

theorem blend_nonneg (hx : 0 ≤ x) : 0 ≤ blend x := by
  intro i
  rw [blend_apply]
  exact Finset.sum_nonneg (fun F _ => mul_nonneg (hx F) ((center_std F).1 i))

theorem blend_mem (hx : x ∈ std (Face V)) : blend x ∈ std V :=
  ⟨blend_nonneg hx.1,(blend_sum x).trans hx.2⟩

theorem continuous_blend : Continuous (blend : Vector (Face V) → Vector V) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem weight_le (hx : 0 ≤ x) (F : Face V) (i : V) (hi : i ∈ F.val) :
    x F * (F.val.card : ℝ)⁻¹ ≤ blend x i := by
  rw [blend_apply]
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun G _ => mul_nonneg (hx G) ((center_std G).1 i)) (Finset.mem_univ F)
  simpa only [center,ite_eq_left hi] using h

theorem face_sub (hx : 0 ≤ x) {F : Face V} (h : x F ≠ 0) : F.val ⊆ support (blend x) := by
  intro i hi
  exact (mem_support _).mpr ((mul_pos (lt_of_le_of_ne (hx F) h.symm)
    (inv_pos.mpr (card_pos F))).trans_le (weight_le hx F i hi)).ne'

theorem last_support (hx : 0 ≤ x) {F : Face V} (h : Last x F) : support (blend x) = F.val := by
  refine Finset.Subset.antisymm ?_ (face_sub hx h.1)
  intro i hi
  by_contra hn
  apply (mem_support _).mp hi
  rw [blend_apply]
  apply Finset.sum_eq_zero
  intro G _
  by_cases hg : x G = 0
  · rw [hg,zero_mul]
  have hie : i ∉ G.val := fun he => hn (h.2 G hg he)
  simp only [center,ite_eq_right hie,mul_zero]

def erase (x : Vector V) (i : V) := Function.update x i 0

omit [Fintype V] in
theorem erase_ne {i j : V} : erase y i j ≠ 0 ↔ j ≠ i ∧ y j ≠ 0 := by
  by_cases h : j=i <;> simp [erase,h]

theorem attained (ho : Ordered x) {F : Face V} (h : Last x F) :
    ∃ i ∈ F.val, blend x i = x F * (F.val.card : ℝ)⁻¹ := by
  let z := erase x F
  have hz (G) (hG : z G ≠ 0) : x G ≠ 0 := (erase_ne.mp hG).2
  have ho' : Ordered z := fun G H hG hH => ho G H (hz _ hG) (hz _ hH)
  have he : ∃ i ∈ F.val, ∀ G, z G ≠ 0 → i ∉ G.val := by
    by_cases h0 : z = 0
    · obtain ⟨i,hi⟩ := F.property
      exact ⟨i,hi,by simp [h0]⟩
    obtain ⟨G,hG⟩ := last_of_ne_zero ho' h0
    have hn : ¬ F.val ⊆ G.val := fun hn =>
      (erase_ne.mp hG.1).1 (le_antisymm (h.2 G (hz _ hG.1)) hn)
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
    exact ⟨i,hi,fun H hH h' => hi' (hG.2 H hH h')⟩
  obtain ⟨i,hi,hh⟩ := he
  refine ⟨i,hi,?_⟩
  rw [blend_apply,Finset.sum_eq_single F]
  · rw [center,ite_eq_left hi]
  · intro G _ hG
    by_cases he : x G = 0
    · rw [he,zero_mul]
    rw [center,ite_eq_right (hh _ (erase_ne.mpr ⟨hG,he⟩)),mul_zero]
  · simp

end Flags

end Transport

end SharpPeriods.Cycles
