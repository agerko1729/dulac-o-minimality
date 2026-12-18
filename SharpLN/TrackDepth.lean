module

public import SharpLN.EdgeDimension
public import SharpLN.ConeModels

/-!
# Regular positions in the family of closed cones
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Track

open Set Filter Function Module
open scoped Topology

noncomputable section

variable {I X : Type*} [DecidableEq I] {age : I → ℕ} {H : I → X → ℝ} (w : Track age H)

def clear : Prop := ∀ i, 0 < w.t i

def middle : Prop := w.x ∈ w.word.face H ∧ w.clear

def endpoint (i : Fin w.size) : Prop :=
  w.x ∈ w.word.face H ∧ w.t i = 0 ∧ ∀ j ≠ i, 0 < w.t j

def extra (i : I) : Prop :=
  age i ≤ w.size ∧ i ∉ w.word.active w.size ∧ H i w.x = 0

variable [Fintype I]

def residue := vanishing H w.x \ w.word.active w.size

theorem residue_mem {i : I} : i ∈ w.residue ↔ H i w.x = 0 ∧ i ∉ w.word.active w.size := by
  simp [residue,vanishing]

theorem active_sub : w.word.active w.size ⊆ vanishing H w.x := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(w.word.cuts_zero H w.x).mp w.mem.1 _ hi⟩

theorem depth_eq : w.depth = w.residue.card + (missing w.t).card := by
  have hc := w.word.active_card w.size le_rfl
  have hh := Finset.card_le_card w.active_sub
  unfold residue
  rw [Finset.card_sdiff_of_subset w.active_sub]
  change (vanishing H w.x).card + (missing w.t).card - w.size = _
  omega

omit [Fintype I] in
theorem no_extra (h : ∀ i, ¬ w.extra i) : w.x ∈ w.word.face H := by
  exact ⟨w.mem,fun i hi ha he => h i ⟨hi,ha,he⟩⟩

theorem ray_zero (h : w.depth ≤ 1) {i : Fin w.size} (hi : w.t i = 0) :
    w.endpoint i ∧ ∀ l, H l w.x = 0 → l ∈ w.word.active w.size := by
  classical
  have hm : i ∈ missing w.t := by simp [missing,hi]
  have hp := Finset.card_pos.mpr ⟨i,hm⟩
  rw [depth_eq] at h
  have ha : ∀ l, H l w.x = 0 → l ∈ w.word.active w.size := by
    intro l hl
    by_contra hn
    have := Finset.card_pos.mpr ⟨l,w.residue_mem.mpr ⟨hl,hn⟩⟩
    omega
  refine ⟨⟨⟨w.mem,fun l _ hn he => hn (ha _ he)⟩,hi,?_⟩,ha⟩
  intro j hj
  refine lt_of_le_of_ne (w.nn j) (fun he => ?_)
  have hn : j ∈ missing w.t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩
  exact hj (Finset.card_le_one.mp (by omega : (missing w.t).card ≤ 1) j hn i hm)

theorem cut_zero (h : w.depth ≤ 1) {i : I} (hi : w.extra i) :
    w.clear ∧ ∀ j, j ∉ w.word.active w.size → H j w.x = 0 → j = i := by
  constructor
  · intro j
    exact lt_of_le_of_ne (w.nn j) (fun he => hi.2.1 ((w.ray_zero h he.symm).2 i hi.2.2))
  intro j hj he
  rw [depth_eq] at h
  exact Finset.card_le_one.mp (by omega : w.residue.card ≤ 1)
    _ (w.residue_mem.mpr ⟨he,hj⟩) _ (w.residue_mem.mpr ⟨hi.2.2,hi.2.1⟩)

theorem young (h : w.depth ≤ 1) {i : I} (hi : w.extra i) (j : I) (hj : age j = w.size+1) :
    H j w.x ≠ 0 := by
  intro he
  have hn : j ∉ w.word.active w.size := by
    intro hn
    obtain ⟨k,hk,rfl⟩ := (w.word.mem_active _ _).mp hn
    have := w.word.born k
    omega
  have he := (w.cut_zero h hi).2 _ hn he
  rw [he] at hj
  have := hi.1
  omega

theorem depth_zero (h : w.depth = 0) : w.middle := by
  rw [depth_eq,Nat.add_eq_zero_iff] at h
  have hs := Finset.card_eq_zero.mp h.1
  have ht := Finset.card_eq_zero.mp h.2
  refine ⟨w.no_extra (fun i hi => ?_),fun j => lt_of_le_of_ne (w.nn j) (fun he => ?_)⟩
  · have hm := w.residue_mem.mpr ⟨hi.2.2,hi.2.1⟩
    simp [hs] at hm
  · have hm : j ∈ missing w.t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩
    simp [ht] at hm

theorem regular (h : w.depth ≤ 1) :
    w.middle ∨ (∃ i, w.endpoint i) ∨ ∃ i, w.extra i := by
  by_cases hz : ∃ i, w.extra i
  · exact .inr (.inr hz)
  by_cases ht : ∃ i, w.t i = 0
  · obtain ⟨i,hi⟩ := ht
    exact .inr (.inl ⟨i,(w.ray_zero h hi).1⟩)
  exact .inl ⟨w.no_extra (not_exists.mp hz),fun j => lt_of_le_of_ne (w.nn j) (fun he => ht ⟨j,he.symm⟩)⟩

end

end SharpLN.FiberDescent.Degree.Track
