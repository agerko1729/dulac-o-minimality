module

public import PeriodGeometry.System
public import PeriodGeometry.MatrixExp

@[expose] public section

/-!
# The rectangular logarithmic system of §3.7

Adjoin the regularized rectangular solution to the coefficient
system. The resulting polynomial rules have degree at most two
in each new entry's equation. Only the left coefficient matrices
need be entries of the coefficient tuple.
-/

set_option autoImplicit false

noncomputable section

open SharpLN.LN SharpLN.Polynomial SharpPeriods.Exponential MvPolynomial

namespace SharpPeriods.Boxes

variable {n m d s B l r t T : ℕ}

abbrev Rect (l r : ℕ) := Matrix (Fin l) (Fin r) ℂ

/-- The right logarithms are indexed only on Euler axes. -/
def rightTerm (t : ℕ) (M : Fin s → Mat r) (Y : Rect l r) (j : Fin n) : Rect l r :=
  if h : j.val < s then (t : ℂ) • Y - Y * M ⟨j.val, h⟩ else 0

/-- The holomorphic, single-valued matrix after removal of the
right monodromies and insertion of the pole shift. -/
structure Rectified (H : ComplexSystem n m s d B 8) (l r t T : ℕ) where
  coeff : Fin n → Fin l → Fin l → Fin m
  residue : Fin s → Mat r
  small : ∀ i u v, ‖residue i u v‖ ≤ T
  value : Space n → Rect l r
  analytic : ∀ z ∈ polydisc n 8, ∀ a b, AnalyticAt ℂ (fun w => value w a b) z
  bounded : ∀ z ∈ polydisc n 8, ∀ a b, ‖value z a b‖ ≤ 1
  equation : ∀ z ∈ polydisc n 8, ∀ a b j,
    mixed s (fun w => value w a b) z j =
      (∑ i, H.value z (coeff j a i) * value z i b) + rightTerm t residue (value z) j a b

namespace Rectified

variable {H : ComplexSystem n m s d B 8} (G : Rectified H l r t T)

local notation "N" => m+l*r
local notation "P" => CPoly (n+N)

/-- Position of the rectangular entry in the enlarged tuple. -/
def index (m : ℕ) (a : Fin l) (b : Fin r) : Fin (m+l*r) :=
  (finProdFinEquiv (a,b)).natAdd m

def entries (z : Space n) : Space N :=
  Fin.append (H.value z) (fun i => G.value z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

@[simp] theorem entries_index (z : Space n) (a : Fin l) (b : Fin r) :
    G.entries z (index m a b) = G.value z a b := by
  simp only [entries, index, Fin.append_right, Equiv.symm_apply_apply]

def state (a : Fin l) (b : Fin r) : P := X ((index m a b).natAdd n)

def old (i : Fin m) : P := X ((i.castAdd (l*r)).natAdd n)

def column : Fin (n+m) → P := Fin.append (fun i => X (i.castAdd N)) old

theorem column_degree (i : Fin (n+m)) : (column (l := l) (r := r) i).totalDegree ≤ 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [column, Fin.append_left, Fin.append_right, old, totalDegree_X, le_refl]

theorem column_norm (i : Fin (n+m)) : norm₁ (column (l := l) (r := r) i) ≤ 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [column, Fin.append_left, Fin.append_right, old, norm₁_X, le_refl]

@[simp] theorem eval_old (i : Fin m) (z : Space n) :
    eval (Fin.append z (G.entries z)) (old i) = H.value z i := by
  simp only [old, eval_X, entries, Fin.append_right, Fin.append_left]

@[simp] theorem eval_state (a : Fin l) (b : Fin r) (z : Space n) :
    eval (Fin.append z (G.entries z)) (state a b) = G.value z a b := by
  simp only [state, eval_X, Fin.append_right, entries_index]

theorem eval_column (z : Space n) (i : Fin (n+m)) :
    eval (Fin.append z (G.entries z)) (column i) = Fin.append z (H.value z) i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [column, Fin.append_left, Fin.append_right, eval_X, eval_old]

def rightRule (j : Fin n) (a : Fin l) (b : Fin r) : P :=
  if h : j.val < s then C (t : ℂ) * state a b +
    ∑ i, state a i * C (-G.residue ⟨j.val, h⟩ i b) else 0

def rule (j : Fin n) (a : Fin l) (b : Fin r) : P :=
  (∑ i, old (G.coeff j a i) * state i b) + G.rightRule j a b

theorem rule_degree (j : Fin n) (a : Fin l) (b : Fin r) : (G.rule j a b).totalDegree ≤ 2 := by
  refine (totalDegree_add ..).trans (max_le ?_ ?_)
  · exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp [old, state])
  · unfold rightRule
    split
    · refine (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp only [state, totalDegree_C, totalDegree_X]; omega)) ?_)
      exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul ..).trans (by simp only [state, totalDegree_C, totalDegree_X]; omega)
    · simp

theorem rule_norm (j : Fin n) (a : Fin l) (b : Fin r) : norm₁ (G.rule j a b) ≤ l+t+r*T := by
  have hleft : norm₁ (∑ i : Fin l, old (G.coeff j a i) * state i b : P) ≤ l := by
    refine (norm₁_sum_le ..).trans ?_
    have h (i : Fin l) : norm₁ (old (G.coeff j a i) * state i b : P) ≤ 1 :=
      (norm₁_mul_le ..).trans (by simp [old, state])
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hright : norm₁ (G.rightRule j a b) ≤ t+r*T := by
    unfold rightRule
    split
    next hj =>
      refine (norm₁_add_le ..).trans (add_le_add ((norm₁_mul_le ..).trans ?_) ((norm₁_sum_le ..).trans ?_))
      · simp only [norm₁_C, state, norm₁_X, mul_one, Complex.norm_natCast, le_refl]
      · have h (i : Fin r) : norm₁ (state a i * C (-G.residue ⟨j.val,hj⟩ i b) : P) ≤ T := by
          refine (norm₁_mul_le ..).trans ?_
          simpa only [state, norm₁_X, norm₁_C, one_mul, norm_neg] using G.small ⟨j.val,hj⟩ i b
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    next => rw [norm₁_zero]; positivity
  rw [add_assoc]
  exact (norm₁_add_le ..).trans (add_le_add hleft hright)

theorem rule_eval (z : Space n) (hz : z ∈ polydisc n 8) (j : Fin n) (a : Fin l) (b : Fin r) :
    mixed s (fun w => G.value w a b) z j = eval (Fin.append z (G.entries z)) (G.rule j a b) := by
  rw [G.equation z hz, rule, eval_add]
  simp only [map_sum, eval_mul, eval_old, eval_state]
  unfold rightRule rightTerm
  split
  · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      eval_add, map_sum, eval_mul, eval_C, eval_state, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  · simp

def weight (B l r t T : ℕ) := B + 1 + l*r*(l+t+r*T)

/-- No flatness assumption on the enlarged system of rank `l`.
Only the mixed derivative identities of the rectangular matrix
are used. -/
def adjoin : ComplexSystem n N s (max d 2) (weight B l r t T) 8 where
  euler := H.euler
  value := G.entries
  analytic z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [entries, Fin.append_left] using H.analytic z hz j
    · simpa only [entries, Fin.append_right] using G.analytic z hz _ _
  bound z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [entries, Fin.append_left]
      exact (H.bound z hz j).trans (Nat.cast_le.mpr (by unfold weight; omega))
    · simp only [entries, Fin.append_right]
      exact (G.bounded z hz ..).trans (by exact_mod_cast (show 1 ≤ weight B l r t T by unfold weight; omega))
  rule i j :=
    Fin.append (fun a => (H.rule a j).eval₂ C column)
      (fun b => G.rule j (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2) i
  degree i j := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left]
      exact (degree_subst _ _ column_degree).trans
        (by simpa only [mul_one] using (H.degree a j).trans (le_max_left d 2))
    · simp only [Fin.append_right]
      exact (G.rule_degree ..).trans (le_max_right ..)
  norm j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have h (a : Fin m) : norm₁ ((H.rule a j).eval₂ C (column (l := l) (r := r))) ≤ norm₁ (H.rule a j) :=
      (norm₁_subst_le _ _ le_rfl column_norm).trans_eq (by simp)
    have h₁ := (Finset.sum_le_sum fun i _ => h i).trans (H.norm j)
    have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun (a : Fin (l*r)) _ =>
      G.rule_norm j (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
    refine (add_le_add h₁ h₂).trans ?_
    simp only [weight, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    linarith
  eqn z hz i j := by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left, Reflection.eval_substitute (G.eval_column z)]
      simpa only [entries, Fin.append_left] using H.eqn z hz a j
    · simp only [Fin.append_right]
      simpa only [entries, Fin.append_right] using G.rule_eval z hz j _ _

theorem adjoin_value (z : Space n) (a : Fin l) (b : Fin r) :
    G.adjoin.value z (index m a b) = G.value z a b := G.entries_index z a b

end Rectified

end SharpPeriods.Boxes
