module

public import SharpLN.CutWords

/-!
# The involution on intermediate faces

Exchange two successive cuts if both were present at
the earlier stage. For a newly introduced cut, switch
between its two signs. The terminal region stays fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Word

open Set Function

noncomputable section

variable {I X E : Type*} [DecidableEq I] {age : I → ℕ} {n : ℕ}
  (u : Word age n) (H : I → X → ℝ) (d : Finset I → Finset I → E)
  (i j : Fin n) (h : j.val = i.val + 1)

include h in
def exchange (ha : age (u.pick j) ≤ i.val) : Word age n where
  pick := u.pick ∘ Equiv.swap i j
  neg := u.neg
  unique := u.unique.comp (Equiv.swap i j).injective
  born k := by
    by_cases hk : k = i
    · subst k; simpa using ha
    by_cases hk' : k = j
    · subst k; simpa using (u.born i).trans (by omega : i.val ≤ j.val)
    simp only [comp_apply,Equiv.swap_apply_of_ne_of_ne hk hk']
    exact u.born k
  assigned := u.assigned

def toggle (s : Finset I) (a : I) := if a ∈ s then s.erase a else insert a s

theorem toggle_mem (s : Finset I) (a b : I) : b ∈ toggle s a ↔
    (b = a ∧ a ∉ s) ∨ (b ≠ a ∧ b ∈ s) := by
  by_cases h : b = a <;> by_cases h' : a ∈ s <;> simp [toggle,h,h']

def reverseSign (ha : i.val < age (u.pick j)) : Word age n where
  pick := u.pick
  neg := toggle u.neg (u.pick j)
  unique := u.unique
  born := u.born
  assigned k hk := by
    rcases (toggle_mem _ _ _).mp hk with ⟨rfl,_⟩ | ⟨_,hk⟩
    · exact ⟨lt_of_le_of_lt (Nat.zero_le _) ha,(u.born j).trans j.isLt.le⟩
    · exact u.assigned _ hk

def switch := if ha : age (u.pick j) ≤ i.val then u.exchange i j h ha
  else u.reverseSign i j (lt_of_not_ge ha)

theorem switch_twice : (u.switch i j h).switch i j h = u := by
  by_cases ha : age (u.pick j) ≤ i.val
  · have hb : age ((u.exchange i j h ha).pick j) ≤ i.val := by simpa [exchange] using u.born i
    simp only [switch,dite_eq_left ha,dite_eq_left hb]
    apply eq_of
    · ext; simp [exchange]
    · rfl
  · have hb : ¬ age ((u.reverseSign i j (lt_of_not_ge ha)).pick j) ≤ i.val := ha
    simp only [switch,dite_eq_right ha,dite_eq_right hb]
    apply eq_of
    · rfl
    · ext a
      by_cases h : a = u.pick j <;> simp [reverseSign,toggle_mem,h]

theorem switch_active (r : ℕ) (hr : r ≠ j.val) : (u.switch i j h).active r = u.active r := by
  unfold switch
  split
  · have ht (k : Fin n) (hk : k.val < r) : (Equiv.swap i j k).val < r := by
      by_cases hi : k = i
      · subst k; rw [Equiv.swap_apply_left]; omega
      by_cases hj : k = j
      · subst k; rw [Equiv.swap_apply_right]; omega
      rwa [Equiv.swap_apply_of_ne_of_ne hi hj]
    ext a
    simp only [mem_active,exchange,comp_apply]
    exact ⟨fun ⟨k,hk,he⟩ => ⟨_,ht k hk,he⟩,
      fun ⟨k,hk,he⟩ => ⟨_,ht k hk,by simpa using he⟩⟩
  · rfl

theorem switch_labels (r : ℕ) (hr : r ≠ j.val) : (u.switch i j h).labels r = u.labels r := by
  unfold labels
  rw [switch_active _ _ _ _ _ hr]
  unfold switch
  split
  · rfl
  · rename_i ha
    ext a
    simp only [Finset.mem_sdiff,Finset.mem_filter,reverseSign,toggle_mem]
    by_cases he : a = u.pick j
    · subst a
      by_cases hb : age (u.pick j) ≤ r
      · have hj : u.pick j ∈ u.active r := (u.pick_active j r).mpr (by omega)
        simp [hj]
      · simp [hb]
    · simp [he]

theorem switch_ray (k : Fin n) (hk : k ≠ i) : (u.switch i j h).ray d k = u.ray d k := by
  have hr : k.val + 1 ≠ j.val := by omega
  unfold ray
  rw [switch_active _ _ _ _ _ hr,switch_labels _ _ _ _ _ hr]

theorem switch_signed {a : I} (ha : a ≠ u.pick j) :
    (u.switch i j h).signed H a = u.signed H a := by
  unfold switch
  split
  · rfl
  · ext; simp [signed,reverseSign,toggle_mem,ha]

theorem switch_zero (x : X) : (u.switch i j h).cuts H x = 0 ↔ u.cuts H x = 0 := by
  rw [cuts_zero,cuts_zero,switch_active _ _ _ _ _ (by omega)]

theorem switch_in {x : X} (hx : x ∈ u.closed H) : x ∈ (u.switch i j h).closed H := by
  refine ⟨(u.switch_zero H i j h x).mpr hx.1,fun a ha => ?_⟩
  by_cases he : a = u.pick j
  · subst a
    have hv := (u.signed_zero H _ _).mp (congrFun hx.1 j)
    rw [((u.switch i j h).signed_zero H _ _).mpr hv]
  · rw [switch_signed _ _ _ _ _ he]
    exact hx.2 _ ha

theorem switch_closed : (u.switch i j h).closed H = u.closed H := by
  exact subset_antisymm (fun _ hx => by simpa only [switch_twice] using (u.switch i j h).switch_in H i j h hx)
    (fun _ hx => u.switch_in H i j h hx)

end

end SharpLN.FiberDescent.Degree.Word
