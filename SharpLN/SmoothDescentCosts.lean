module

public import SharpLN.OrdinaryCosts

@[expose] public section

/-!
# Budget for iterating tangent tests

Each recursive level permits a fresh smooth decomposition.
The recursion depth is bounded by the ambient dimension.
-/

namespace SharpLN.SmoothSA

open AnnularRecursion

set_option autoImplicit false

def grow (a : ℕ → ℕ) (N : ℕ) := (4*N+2)^(runningMax a N + 1)

def tree (a : ℕ → ℕ) (k N : ℕ) := ((grow a)^[k] N + 2)^(2*k+1)

private theorem powPR : Primrec₂ (fun i j : ℕ => i^j) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem grow_primrec {a : ℕ → ℕ} (h : Primrec a) : Primrec (grow a) :=
  powPR.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
    (Primrec.succ.comp (runningMax_primrec h))

theorem tree_primrec {a : ℕ → ℕ} (h : Primrec a) : Primrec₂ (tree a) :=
  (powPR.comp (Primrec.nat_add.comp (Primrec.nat_iterate .fst .snd ((grow_primrec h).comp₂ .right))
    (.const _)) (Primrec.succ.comp (Primrec.nat_mul.comp (.const _) .fst))).to₂

theorem grow_covers {m N : ℕ} (a : ℕ → ℕ) (hm : m ≤ N) : (4*N+2)^a m ≤ grow a N :=
  Nat.pow_le_pow_right (by omega) ((le_runningMax a hm).trans (Nat.le_succ _))

theorem grow_up (a : ℕ → ℕ) (N : ℕ) : N ≤ grow a N := by
  exact (show N ≤ (4*N+2)^1 by simp; omega).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem tree_up (a : ℕ → ℕ) (k N : ℕ) : N ≤ (grow a)^[k] N := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (grow_up _ _)

theorem le_tree (a : ℕ → ℕ) (k N : ℕ) : N ≤ tree a k N := by
  have h := tree_up a k N
  unfold tree
  exact (show N ≤ ((grow a)^[k] N + 2)^1 by simp; omega).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem tree_next (a : ℕ → ℕ) (k N : ℕ) :
    2 * (grow a N * tree a k (grow a N)) ≤ tree a (k+1) N := by
  have h := tree_up a k (grow a N)
  unfold tree
  rw [Function.iterate_succ_apply, show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add _ 2,
    ← mul_assoc, pow_two]
  gcongr <;> omega

end SharpLN.SmoothSA
