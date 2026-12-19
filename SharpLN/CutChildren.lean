module

public import SharpLN.CutWords

/-!
# Adding a terminal face

The signs of newly introduced cuts are uniquely determined
when none of these cuts vanish.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Word

open Set Function

noncomputable section

variable {I X : Type*} [DecidableEq I] {age : I → ℕ} {n : ℕ}
  (u : Word age n) (H : I → X → ℝ) (x : X)

abbrev parent (v : Word age (n+1)) := v.take (Nat.le_succ n)

abbrev endCut (v : Word age (n+1)) := v.pick (Fin.last n)

theorem end_not (v : Word age (n+1)) : v.endCut ∉ v.parent.active n := by
  rw [take_active _ _ le_rfl,pick_active]
  exact lt_irrefl n

theorem child_prefix (v : Word age (n+1)) : Fin.init (v.cuts H x) = v.parent.cuts H x :=
  funext fun i => (v.take_cuts H (Nat.le_succ n) x i).symm

theorem child_last (v : Word age (n+1)) :
    v.cuts H x (Fin.last n) = v.parent.signed H v.endCut x :=
  (congrFun (v.take_signed H (Nat.le_succ n) v.endCut (v.born (Fin.last n))) x).symm

theorem exists_child [Fintype I] (hx : x ∈ u.closed H) (i : I) (ha : age i ≤ n)
    (hi : i ∉ u.active n) (he : H i x = 0) :
    ∃ v : Word age (n+1), v.parent = u ∧ v.endCut = i ∧ x ∈ v.closed H := by
  classical
  have hn : i ∉ range u.pick := by
    rintro ⟨j,rfl⟩
    exact hi ((u.pick_active j n).mpr j.isLt)
  let p : Fin (n+1) → I := Fin.snoc u.pick i
  let s := u.neg ∪ Finset.univ.filter (fun j => age j = n+1 ∧ H j x < 0)
  have hm (j) : j ∈ s ↔ j ∈ u.neg ∨ (age j = n+1 ∧ H j x < 0) := by simp [s]
  have hu (j) : age (p j) ≤ j.val := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [p] using ha
    · simpa [p] using u.born k
  have hs (j) (hj : j ∈ s) : 0 < age j ∧ age j ≤ n+1 := by
    rcases (hm j).mp hj with h|h
    · have := u.assigned _ h; omega
    · omega
  let v : Word age (n+1) := ⟨p,s,Fin.snoc_injective_of_injective u.unique hn,hu,hs⟩
  have hpar : v.parent = u := by
    apply eq_of
    · exact Fin.init_snoc (α := fun _ => I) i u.pick
    · ext j
      change j ∈ s.filter (fun i => age i ≤ n) ↔ j ∈ u.neg
      rw [Finset.mem_filter,hm]
      exact ⟨by rintro ⟨h|h,hj⟩; exact h; omega,fun h => ⟨Or.inl h,(u.assigned j h).2⟩⟩
  have hend : v.endCut = i := Fin.snoc_last (α := fun _ => I) i u.pick
  refine ⟨v,hpar,hend,?_,?_⟩
  · refine funext (Fin.lastCases ?_ fun j => ?_)
    · rw [child_last,hend]
      exact (v.parent.signed_zero _ _ _).mpr he
    · have := congrFun (child_prefix H x v) j
      rw [hpar,hx.1] at this
      exact this
  · intro j hj
    by_cases ht : age j ≤ n
    · rw [← v.take_signed H (Nat.le_succ n) j ht]
      change 0 ≤ v.parent.signed H j x
      rw [hpar]
      exact hx.2 _ ht
    have hu : j ∉ u.neg := fun hm => ht (u.assigned j hm).2
    have hz : j ∈ v.neg ↔ H j x < 0 := by simp [v,hm,hu,show age j = n+1 by omega]
    by_cases h : j ∈ v.neg
    · simpa [signed,h] using (hz.mp h).le
    · simpa [signed,h] using le_of_not_gt (mt hz.mpr h)

theorem assigned_value (hx : x ∈ u.closed H) (j : I) (hj : age j ≤ n) (hz : H j x ≠ 0) :
    j ∈ u.neg ↔ H j x < 0 := by
  have ht := hx.2 _ hj
  by_cases hi : j ∈ u.neg
  · simpa [hi] using lt_of_le_of_ne (show H j x ≤ 0 by simpa [signed,hi] using ht) hz
  · simpa [hi,signed] using ht

theorem child_unique {v w : Word age (n+1)} (h : v.parent = w.parent) (hr : v.endCut = w.endCut)
    (hv : x ∈ v.closed H) (hw : x ∈ w.closed H) (hz : ∀ i, age i = n+1 → H i x ≠ 0) : v = w := by
  apply eq_of
  · refine funext (Fin.lastCases hr (fun j => ?_))
    exact congrArg (fun u : Word age n => u.pick j) h
  · ext i
    by_cases hi : age i ≤ n
    · have he := congrArg (fun u : Word age n => i ∈ u.neg) h
      simpa [parent,take,hi] using he
    by_cases hj : age i ≤ n+1
    · have hn := hz i (by omega)
      exact (v.assigned_value H x hv _ hj hn).trans (w.assigned_value H x hw _ hj hn).symm
    · exact iff_of_false (fun h => hj (v.assigned _ h).2) (fun h => hj (w.assigned _ h).2)

end

end SharpLN.FiberDescent.Degree.Word
