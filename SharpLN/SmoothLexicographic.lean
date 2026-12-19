module

public import SharpLN.SmoothSemialgebraic

@[expose] public section

/-!
# Lexicographic minimization on compact sets

Minimize one coordinate at a time, keeping all previous
coordinates fixed. The resulting unique minimum has a
description by polynomial inequalities.
-/

namespace SharpLN.SmoothSA

open Set

noncomputable section

set_option autoImplicit false

variable {m : ℕ} {K : Set (Space m)}

def LexLE (x y : Space m) : Prop := ∀ i, (∀ j, j < i → x j = y j) → x i ≤ y i

theorem LexLE.antisymm {x y : Space m} (h : LexLE x y) (h' : LexLE y x) : x = y := by
  have he (k : ℕ) : ∀ i : Fin m, i.val < k → x i = y i := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      have hu (j : Fin m) (hj : j < i) : x j = y j := ih j (by omega)
      exact le_antisymm (h i hu) (h' i fun j hj => (hu j hj).symm)
  exact funext fun i => he m i i.isLt

theorem lex_minimum (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, LexLE x y := by
  have hm (k : ℕ) (hk : k ≤ m) : ∃ x ∈ K, ∀ y ∈ K, ∀ i : Fin m, i.val < k →
      (∀ j, j < i → x j = y j) → x i ≤ y i := by
    induction k with
    | zero =>
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,hx,fun _ _ i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      obtain ⟨x,hx,hl⟩ := ih (by omega)
      let T := {y : Space m | ∀ j, j < i → y j = x j}
      have hT : IsClosed T := by
        simp only [T, ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply j) continuous_const
      have hxt : x ∈ K ∩ T := ⟨hx,fun _ _ => rfl⟩
      obtain ⟨z,hz,hmin⟩ := (hc.inter_right hT).exists_isMinOn ⟨x,hxt⟩ (continuous_apply i).continuousOn
      refine ⟨z,hz.1,fun y hy j hj he => ?_⟩
      have hji : j ≤ i := Nat.le_of_lt_succ hj
      rcases hji.eq_or_lt with rfl | hlt
      · exact hmin ⟨hy,fun l hl => (he l hl).symm.trans (hz.2 l hl)⟩
      · rw [hz.2 j hlt]
        exact hl y hy j hlt fun l hlj => (hz.2 l (hlj.trans hlt)).symm.trans (he l hlj)
  obtain ⟨x,hx,h⟩ := hm m le_rfl
  exact ⟨x,hx,fun y hy i => h y hy i i.isLt⟩

end
end SharpLN.SmoothSA
