module

public import PeriodPsi

@[expose] public section

/-!
# Polynomial constraints on period charts

One sum of squares imposes any finite list of equalities. The number
of equalities and the sizes of their coefficients do not enter the
degree budget.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.LN SharpLN.Filtration SharpLN.Formula

namespace SharpPeriods.Boxes

variable {a n F D d : ℕ} {ι : Type*}

abbrev RPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

theorem psi_arity {X : Set (RealSpace n)} (h : Psi n X F D) : n ≤ F :=
  arity_le (by intro n X F D hX; cases hX <;> omega) h

@[simp] theorem front_app (x : RealSpace n) (y : RealSpace a) :
    front (Nat.le_add_right n a) (Fin.append x y) = x :=
  funext fun _ => Fin.append_left _ _ _

@[simp] theorem back_app (x : RealSpace n) (y : RealSpace a) :
    back (Nat.le_add_left a n) (Fin.append x y) = y := by
  funext i
  have he : rightIndex (Nat.le_add_left a n) i = Fin.natAdd n i :=
    Fin.ext (by simp [rightIndex])
  simp only [back, he, Fin.append_right]

@[simp] theorem app_sides (z : RealSpace (n+a)) :
    Fin.append (front (Nat.le_add_right n a) z) (back (Nat.le_add_left a n) z) = z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]
    exact congrArg z (Fin.ext (by simp [rightIndex]))

theorem project_app {S : Set (RealSpace (n+a))} (h : Psi (n+a) S F D) :
    Psi n {x | ∃ y : RealSpace a, Fin.append x y ∈ S} F D := by
  have he : {x : RealSpace n | ∃ y : RealSpace a, Fin.append x y ∈ S} =
      front (Nat.le_add_right n a) '' S := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Fin.append x y, hy, front_app x y⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨back (Nat.le_add_left a n) z, by rwa [app_sides]⟩
  rw [he]
  exact project_many _ _ h

theorem last_block {S : Set (RealSpace n)} (h : Psi n S F D) (a : ℕ) :
    Psi (n+a) (front (Nat.le_add_right n a) ⁻¹' S) (F+a) D := by
  induction a with
  | zero => exact h
  | succ a ih => exact ih.last

theorem first_block {S : Set (RealSpace a)} (h : Psi a S F D) (n : ℕ) :
    Psi (n+a) (back (Nat.le_add_left a n) ⁻¹' S) (F+n) D :=
  (first_many _ _ h).enlarge (by omega) le_rfl

/-- Finite unions and intersections cost the sum of the degrees, even
when the indexing set is empty. -/
theorem finite_sum_cost (s : Finset ι) (X : ι → Set (RealSpace n)) (δ : ι → ℕ)
    (hn : n ≤ F) (h : ∀ i ∈ s, Psi n (X i) F (δ i)) :
    Psi n (⋂ i ∈ s, X i) F (∑ i ∈ s, δ i) ∧ Psi n (⋃ i ∈ s, X i) F (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : RPoly n) = univ := by ext; simp [zeros]
    have hu := (Cost.poly (A := Leaves) (0 : RPoly n)).enlarge hn le_rfl
    simpa [he] using And.intro hu hu.compl
  | @insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hx := h i (Finset.mem_insert_self _ _)
    rw [Finset.set_biInter_insert, Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact ⟨(hx.inter h₁).enlarge (by omega) le_rfl, (hx.union h₂).enlarge (by omega) le_rfl⟩

/-- Simultaneous equations, including the empty system. -/
theorem equations_cost [Fintype ι] (p : ι → RPoly n) (hd : ∀ i, (p i).totalDegree ≤ d) :
    Psi n {x | ∀ i, eval x (p i) = 0} n (2*d) := by
  let q := ∑ i, (p i)^2
  have hq : q.totalDegree ≤ 2*d := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hd i))
  have he : {x : RealSpace n | ∀ i, eval x (p i) = 0} = zeros q := by
    ext x
    simp only [zeros, mem_ofPred_eq, q, map_sum, eval_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp
  rw [he]
  exact (Cost.poly _).enlarge le_rfl hq

/-- Pull back a predicate by a polynomial map. -/
theorem polynomial_pullback {S : Set (RealSpace a)} (h : Psi a S F D)
    (p : Fin a → RPoly n) (hd : ∀ i, (p i).totalDegree ≤ d) :
    Psi n {x | (fun i => eval x (p i)) ∈ S} (F+n) (D + 2*max 1 d) := by
  let q (i : Fin a) : RPoly (n+a) :=
    X (Fin.natAdd n i) - rename (Fin.castAdd a) (p i)
  have hq (i) : (q i).totalDegree ≤ max 1 d :=
    (totalDegree_sub ..).trans (max_le_max (by simp) ((totalDegree_rename_le ..).trans (hd i)))
  let W := back (Nat.le_add_left a n) ⁻¹' S ∩ {z | ∀ i, eval z (q i) = 0}
  have he : {x : RealSpace n | (fun i => eval x (p i)) ∈ S} =
      {x | ∃ y, Fin.append x y ∈ W} := by
    ext x
    have hv (y : RealSpace a) : Fin.append x y ∈ W ↔ y ∈ S ∧ y = fun i => eval x (p i) := by
      have hy : Fin.append x y ∘ Fin.castAdd a = x := funext fun i => Fin.append_left ..
      simp only [W, mem_inter_iff, mem_preimage, back_app, mem_ofPred_eq, q, eval_sub, eval_X,
        Fin.append_right, eval_rename, hy, sub_eq_zero, funext_iff]
    simp only [mem_ofPred_eq, hv, exists_eq_right]
  rw [he]
  have ha := psi_arity h
  exact project_app (((first_block h n).inter (equations_cost q hq)).enlarge (by omega) le_rfl)

end SharpPeriods.Boxes
