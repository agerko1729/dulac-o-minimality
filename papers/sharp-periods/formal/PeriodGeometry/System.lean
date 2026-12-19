module

public import PeriodGeometry.Reflection

@[expose] public section

/-!
# A complex polynomial system gives a tuple over the reals

The inputs can take complex values on the real box. After replacing
each value by its real and imaginary coordinates one obtains the
holomorphic tuple required by §2.1. For polar pullbacks we let the
caller supply rules already evaluated on the split coordinates,
to charge each polynomial substitution only once.
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial SharpLN.LN SharpLN.Polynomial

namespace SharpPeriods.Boxes

variable {n m d s k B : ℕ} {R : ℝ}

/-- Holomorphic mixed differential system on a full complex polydisc. -/
structure ComplexSystem (n m s d B : ℕ) (R : ℝ) where
  euler : s ≤ n
  value : Space n → Space m
  analytic : ∀ z ∈ polydisc n R, ∀ i, AnalyticAt ℂ (fun w => value w i) z
  bound : ∀ z ∈ polydisc n R, ∀ i, ‖value z i‖ ≤ B
  rule : Fin m → Fin n → CPoly (n+m)
  degree : ∀ i j, (rule i j).totalDegree ≤ d
  norm : ∀ j, ∑ i, norm₁ (rule i j) ≤ B
  eqn : ∀ z ∈ polydisc n R, ∀ i j,
    mixed s (fun w => value w i) z j = eval (Fin.append z (value z)) (rule i j)

namespace Reflection

/-- Make a tuple from the complex-valued entries and polynomial
rules on the split coordinates. -/
def tuple (g : Space n → Space m) (P : Fin m → Fin n → CPoly (n+(m+m)))
    (hn : n ≤ k) (hm : m+m ≤ k) (hs : s ≤ n) (hk : 2 ≤ k)
    (hr : 1 < R) (hR : 1/(R-1) ≤ k)
    (ha : ∀ z ∈ polydisc n R, ∀ i, AnalyticAt ℂ (fun w => g w i) z)
    (hb : ∀ z ∈ polydisc n R, ∀ i, ‖g z i‖ ≤ k)
    (hp : ∀ i j, (P i j).totalDegree ≤ k)
    (hw : ∀ j, 2 * ∑ i, norm₁ (P i j) ≤ k)
    (he : ∀ z ∈ polydisc n R, ∀ i j,
      mixed s (fun w => g w i) z j = eval (Fin.append z (split g z)) (P i j)) :
    Tuple n (m+m) s k where
  arity := hn
  length := hm
  euler := hs
  level := hk
  radius := R
  large := hr
  gap := hR
  value := split g
  holomorphic z hz i := by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i <;>
      simp only [split, Fin.append_left, Fin.append_right] <;>
      exact part_analytic _ (ha z hz t) (ha _ (polydisc_star hz) t)
  bounded z hz i := by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i <;>
      simp only [split, Fin.append_left, Fin.append_right] <;>
      exact part_bound (by simp) (hb z hz t) (hb _ (polydisc_star hz) t)
  real x _ i := split_real _ _ _
  rule i j := Fin.append (fun t => partRule reScale (P t j)) (fun t => partRule imScale (P t j)) i
  degree i j := by
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right] <;>
      exact (partRule_degree ..).trans (hp t j)
  norm j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have h {a : ℂ} (h₀ : ‖a‖ = 1/2) : ∑ t, norm₁ (partRule a (P t j)) ≤ ∑ t, norm₁ (P t j) :=
      Finset.sum_le_sum (fun t _ => partRule_norm h₀ _)
    linarith [hw j, h re_norm, h im_norm]
  eqn z hz i j := by
    have h (a : ℂ) (t : Fin m) :
        mixed s (part a (fun w => g w t)) z j =
          eval (Fin.append z (split g z)) (partRule a (P t j)) := by
      rw [part_mixed a (ha _ hz t) (ha _ (polydisc_star hz) t), partRule_eval]
      simp only [part, he _ hz, he _ (polydisc_star hz)]
    refine Fin.addCases (fun t => ?_) (fun t => ?_) i
    · simpa only [mixed, split, Fin.append_left] using h reScale t
    · simpa only [mixed, split, Fin.append_right] using h imScale t

/-- One complex coordinate as a polynomial in two independent coordinates. -/
def pair (u v : Fin n) : CPoly n := X u + C Complex.I * X v

theorem pair_degree (u v : Fin n) : (pair u v).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))

theorem pair_norm (u v : Fin n) : norm₁ (pair u v) ≤ 2 := by
  have h := norm₁_mul_le (C Complex.I) (X v)
  simp only [norm₁_C, norm₁_X, Complex.norm_I, mul_one] at h
  refine (norm₁_add_le ..).trans ?_
  rw [norm₁_X]
  linarith

def state (n : ℕ) (i : Fin m) : CPoly (n+(m+m)) :=
  pair ((i.castAdd m).natAdd n) ((i.natAdd m).natAdd n)

@[simp] theorem eval_state (g : Space n → Space m) (z : Space n) (i : Fin m) :
    eval (Fin.append z (split g z)) (state n i) = g z i := by
  simp only [state, pair, eval_add, eval_mul, eval_X, eval_C, Fin.append_right, join_split]

theorem eval_substitute {a : ℕ} {p : CPoly a} {w : Fin a → CPoly n} {z : Space n} {x : Space a}
    (h : ∀ i, eval z (w i) = x i) : eval z (p.eval₂ C w) = eval x p := by
  have he : (eval z).comp C = RingHom.id ℂ := by ext; simp
  rw [eval_eval₂, he, funext h, eval₂_id]

end Reflection

namespace ComplexSystem

open Reflection

variable (G : ComplexSystem n m s d B R)

/-- Simultaneous substitution. The coefficient norm is summed over
the entries before the factor depending on the degree is applied. -/
theorem subst_norm {a : ℕ} (j : Fin n) (w : Fin (n+m) → CPoly a) (hw : ∀ i, norm₁ (w i) ≤ 2) :
    ∑ i, norm₁ ((G.rule i j).eval₂ C w) ≤ B * (2 : ℝ)^d := by
  calc
    _ ≤ ∑ i, norm₁ (G.rule i j) * (2 : ℝ)^d := Finset.sum_le_sum fun i _ =>
      (norm₁_subst_le _ _ (by norm_num) hw).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (G.degree i j)) (norm₁_nonneg _))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (G.norm j) (by positivity)

def column (n m : ℕ) : Fin (n+m) → CPoly (n+(m+m)) :=
  Fin.append (fun i => X (i.castAdd (m+m))) (state n)

theorem column_degree (i : Fin (n+m)) : (column n m i).totalDegree ≤ 1 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp [column]
  · simpa only [column, Fin.append_right, state] using pair_degree _ _

theorem column_norm (i : Fin (n+m)) : norm₁ (column n m i) ≤ 2 := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp [column]
  · simpa only [column, Fin.append_right, state] using pair_norm _ _

/-- A level for the complex system without a change of arguments. -/
def splitLevel (n m d B gap : ℕ) :=
  max 2 (max gap (max (n+(m+m)) (max d (2 * (B * 2^d)))))

def realTuple (gap : ℕ) (hr : 1 < R) (hg : 1/(R-1) ≤ gap) :
    Tuple n (m+m) s (splitLevel n m d B gap) := by
  let L := splitLevel n m d B gap
  have hL : 2 * (B * 2^d) ≤ L := by unfold L splitLevel; omega
  refine tuple G.value (fun i j => (G.rule i j).eval₂ C (column n m))
    (by unfold splitLevel; omega) (by unfold splitLevel; omega) G.euler
    (by unfold splitLevel; omega) hr (hg.trans (Nat.cast_le.mpr (by unfold splitLevel; omega)))
    G.analytic ?_ ?_ ?_ ?_
  · intro z hz i
    refine (G.bound z hz i).trans (Nat.cast_le.mpr ?_)
    have := Nat.le_mul_of_pos_right B (show 0 < 2^d by positivity)
    unfold L at hL
    omega
  · intro i j
    have h := degree_subst (G.rule i j) (column n m) column_degree
    rw [mul_one] at h
    exact h.trans ((G.degree i j).trans (by unfold splitLevel; omega))
  · intro j
    have h := G.subst_norm j (column n m) column_norm
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by exact_mod_cast hL)
  · intro z hz i j
    rw [G.eqn z hz]
    symm
    apply eval_substitute
    intro l
    refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;> simp [column]

theorem realTuple_value (gap : ℕ) (hr : 1 < R) (hg : 1/(R-1) ≤ gap) :
    (G.realTuple gap hr hg).value = split G.value := rfl

end ComplexSystem

end SharpPeriods.Boxes
