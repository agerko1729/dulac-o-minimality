module

public import SharpLN.Filtration
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Copying predicate arguments (Corollary 1.3)

The assignment need not have permutation or pullback rules. Free
coordinates are put first and the predicate coordinates are projected
out last. One sum of squares handles every equation, including
constants and repeated arguments.
-/

namespace SharpLN.Formula

open LN Filtration Set MvPolynomial

set_option autoImplicit false

noncomputable section

variable {A : Assignment} {a n v F D : ℕ}

/-- Project to the first coordinates. -/
def front (h : v ≤ n) (x : RealSpace n) : RealSpace v := fun i => x (Fin.castLE h i)

/-- Index in a final block of coordinates. -/
def rightIndex (h : a ≤ n) (i : Fin a) : Fin n := ⟨n-a+i.val, by omega⟩

/-- Project to the final coordinates. -/
def back (h : a ≤ n) (x : RealSpace n) : RealSpace a := fun i => x (rightIndex h i)

/-- Project out a whole final block with no increase in either index. -/
theorem project_many (h : v ≤ n) (X : Set (RealSpace n)) (hc : Cost A n X F D) :
    Cost A v (front h '' X) F D := by
  induction n, h using Nat.le_induction with
  | base =>
    have hi : front (le_rfl : v ≤ v) = id := rfl
    simpa only [hi, image_id] using hc
  | succ n h ih =>
    have hi : front (show v ≤ n+1 by omega) = front h ∘ Fin.init := rfl
    rw [hi, image_comp]
    exact ih _ hc.project

/-- Add a whole initial block of free variables. -/
theorem first_many (h : a ≤ n) (X : Set (RealSpace a)) (hc : Cost A a X F D) :
    Cost A n (back h ⁻¹' X) (F + (n-a)) D := by
  induction n, h using Nat.le_induction with
  | base =>
    have hi : back (le_rfl : a ≤ a) = id := by
      funext x i
      simp [back, rightIndex]
    simpa only [hi, preimage_id, Nat.sub_self, add_zero] using hc
  | succ n h ih =>
    have hi : back (show a ≤ n+1 by omega) = back h ∘ Fin.tail := by
      funext x i
      change x (rightIndex _ i) = x (rightIndex h i).succ
      apply congrArg x
      apply Fin.ext
      simp only [rightIndex, Fin.val_succ]
      omega
    rw [hi, preimage_comp]
    exact ih.first.enlarge (by omega) le_rfl

/-- A coordinate of the context or a real constant. -/
abbrev Arg (v : ℕ) := Fin v ⊕ ℝ

/-- The ordered arguments of a predicate evaluated in a context. -/
def args (σ : Fin a → Arg v) (x : RealSpace v) : RealSpace a :=
  fun i => Sum.elim x id (σ i)

/-- Polynomial selecting an argument from the first `v` coordinates. -/
def entry (h : v ≤ n) : Arg v → MvPolynomial (Fin n) ℝ
  | .inl i => X (Fin.castLE h i)
  | .inr c => C c

theorem entry_eval (h : v ≤ n) (x : RealSpace n) (s : Arg v) :
    eval x (entry h s) = Sum.elim (front h x) id s := by
  cases s <;> simp [entry, front]

theorem entry_degree (h : v ≤ n) (s : Arg v) : (entry h s).totalDegree ≤ 1 := by
  cases s <;> simp [entry]

/-- One quadratic imposes agreement of every original argument. -/
def copying (σ : Fin a → Arg v) : MvPolynomial (Fin (v+a)) ℝ :=
  ∑ i, (X (rightIndex (Nat.le_add_left a v) i) - entry (Nat.le_add_right v a) (σ i))^2

theorem copying_degree (σ : Fin a → Arg v) : (copying σ).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  let p := X (rightIndex (Nat.le_add_left a v) i) - entry (Nat.le_add_right v a) (σ i)
  have hp : p.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (entry_degree _ _))
  have hh := totalDegree_pow p 2
  change (p^2).totalDegree ≤ 2
  omega

theorem copying_iff (σ : Fin a → Arg v) (x : RealSpace (v+a)) :
    x ∈ zeros (copying σ) ↔
      back (Nat.le_add_left a v) x = args σ (front (Nat.le_add_right v a) x) := by
  change eval x (copying σ) = 0 ↔ _
  simp only [copying, map_sum, eval_pow, eval_sub, eval_X, entry_eval]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero, funext_iff, back, args]

private theorem front_append (x : RealSpace v) (y : RealSpace a) :
    front (Nat.le_add_right v a) (Fin.append x y) = x := by
  funext i
  exact Fin.append_left x y i

private theorem back_append (x : RealSpace v) (y : RealSpace a) :
    back (Nat.le_add_left a v) (Fin.append x y) = y := by
  funext i
  unfold back
  have he : rightIndex (Nat.le_add_left a v) i = Fin.natAdd v i := by
    apply Fin.ext
    simp [rightIndex]
  rw [he, Fin.append_right]

/-- Simultaneous pullback costs at most two in degree. -/
theorem pullback {X : Set (RealSpace a)} (h : Cost A a X F D) (ha : a ≤ F)
    (σ : Fin a → Arg v) :
    Cost A v (args σ ⁻¹' X) (F+v) (D+2) := by
  let B := back (Nat.le_add_left a v)
  let T := front (Nat.le_add_right v a)
  have hset : args σ ⁻¹' X = T '' (B ⁻¹' X ∩ zeros (copying σ)) := by
    ext x
    constructor
    · intro hx
      let y := args σ x
      refine ⟨Fin.append x y, ⟨?_, ?_⟩, front_append x y⟩
      · change back _ (Fin.append x y) ∈ X
        rw [back_append]
        exact hx
      · rw [copying_iff, back_append, front_append]
    · rintro ⟨z, ⟨hz, he⟩, rfl⟩
      change args σ (T z) ∈ X
      change B z ∈ X at hz
      have eqn : B z = args σ (T z) := (copying_iff σ z).mp he
      rwa [← eqn]
  rw [hset]
  have hB := first_many (Nat.le_add_left a v) X h
  have hi := hB.inter (Cost.poly (copying σ))
  have hd := copying_degree σ
  exact (project_many (Nat.le_add_right v a) _ hi).enlarge (by omega) (by omega)

end

end SharpLN.Formula
