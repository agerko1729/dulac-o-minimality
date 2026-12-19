module

public import SharpLN.StripCharts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Chain and test system on an individual strip chart

The coordinate substitution is affine. Slot 0 of the new chain
is the reciprocal of the normalized coordinate. Every old slot
moves to its successor. The small strip scale occurs only in
coefficients of the affine substitution, never in a denominator
of a rule. No test coefficient bound is used.
-/

namespace SharpLN.Annular.Strip

open SharpLN.Polynomial SharpLN.AnnularRecursion MvPolynomial

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {B m d : ℕ} {l : ℝ}
  (S : Strip A B)

def entries (g : (ι → ℂ) → Fin m → ℂ) (z : ι → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons (S.invU z) (g (S.chart z))

def column : ι ⊕ Fin m → Poly ι (m + 1)
  | .inl j => C (S.offset j) + C (S.slope j) * X (.inl j)
  | .inr k => X (.inr k.succ)

def pull (p : Poly ι m) : Poly ι (m + 1) := p.eval₂ C S.column

theorem pull_degree (p : Poly ι m) : (S.pull p).totalDegree ≤ p.totalDegree := by
  have h (j : ι ⊕ Fin m) : (S.column j).totalDegree ≤ 1 := by
    cases j with
    | inr h => simp [column]
    | inl j =>
      exact (totalDegree_add _ _).trans
        (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  simpa only [pull, mul_one] using degree_subst p _ h

theorem pull_norm (p : Poly ι m) : norm₁ (S.pull p) ≤ norm₁ p * 4 ^ p.totalDegree := by
  apply norm₁_subst_le _ _ (by norm_num)
  intro j
  cases j with
  | inr h => norm_num [column]
  | inl j =>
    refine (norm₁_add_le _ _).trans ?_
    have ht := norm₁_mul_le (C (S.slope j) : Poly ι (m + 1)) (X (.inl j))
    simp only [norm₁_C, norm₁_X, mul_one] at ht ⊢
    linarith [S.norm_slope j, S.norm_offset j]

theorem pull_eval (p : Poly ι m) (g : (ι → ℂ) → Fin m → ℂ) (z : ι → ℂ) :
    onGraph (S.pull p) (S.entries g) z = onGraph p g (S.chart z) := by
  let y := Sum.elim z (S.entries g z)
  have h (j : ι ⊕ Fin m) : eval y (S.column j) = Sum.elim (S.chart z) (g (S.chart z)) j := by
    cases j <;> simp [column, chart, y, entries]
  have he : (eval y).comp C = RingHom.id ℂ := by ext a; simp
  change eval y (eval₂ C S.column p) = _
  rw [eval_eval₂, he, funext h, eval₂_id]
  rfl

/-- Multiplier for each pulled-back Euler or ordinary rule. -/
def factor (j : ι) : Poly ι (m + 1) :=
  if j = S.i then C (β B : ℂ) * X (.inr 0)
  else if j ∈ A.euler then 1 else C (R B : ℂ)

def reciprocalRule (j : ι) : Poly ι (m + 1) :=
  if j = S.i then C (-(β B : ℂ)) * X (.inr 0) ^ 2 else 0

theorem factor_degree (j : ι) : (S.factor (m := m) j).totalDegree ≤ 1 := by
  unfold factor
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  · split <;> simp

theorem factor_norm (j : ι) : norm₁ (S.factor (m := m) j) ≤ 2 := by
  unfold factor
  split
  · refine (norm₁_mul_le _ _).trans ?_
    rw [norm₁_C, norm₁_X, mul_one, Complex.norm_real, Real.norm_of_nonneg (β_pos S.size).le]
    unfold β
    linarith [margin_small S.size]
  · split
    · norm_num
    · rw [norm₁_C, Complex.norm_real, Real.norm_of_nonneg (R_pos S.size).le]
      unfold R
      linarith [margin_small S.size]

theorem reciprocal_degree (j : ι) : (S.reciprocalRule (m := m) j).totalDegree ≤ 2 := by
  unfold reciprocalRule
  split
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (by simp)
  · simp

theorem reciprocal_norm (j : ι) : norm₁ (S.reciprocalRule (m := m) j) ≤ 2 := by
  unfold reciprocalRule
  split
  · refine (norm₁_mul_le _ _).trans ?_
    rw [norm₁_C, norm_neg, Complex.norm_real, Real.norm_of_nonneg (β_pos S.size).le]
    have h : norm₁ ((X (.inr 0) : Poly ι (m + 1)) ^ 2) ≤ 1 :=
      (norm₁_pow_le _ _).trans (by simp)
    exact (mul_le_of_le_one_right (β_pos S.size).le h).trans
      (by unfold β; linarith [margin_small S.size])
  · norm_num

theorem rule_norm (p : Poly ι m) (j : ι) (hd : p.totalDegree ≤ B) (hn : norm₁ p ≤ B) :
    norm₁ (S.factor j * S.pull p) ≤ growth B := by
  have hB := S.size
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have ht : 4 ≤ 10 ^ 8 * (B : ℝ) := by linarith
  calc
    _ ≤ norm₁ (S.factor j) * norm₁ (S.pull p) := norm₁_mul_le _ _
    _ ≤ 2 * (norm₁ p * 4 ^ p.totalDegree) :=
      mul_le_mul (S.factor_norm j) (S.pull_norm p) (norm₁_nonneg _) (by positivity)
    _ ≤ 2 * ((B : ℝ) * 4 ^ B) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hn (pow_le_pow_right₀ (by norm_num) hd) (by positivity) (by positivity))
        (by positivity)
    _ ≤ (10 ^ 8 * (B : ℝ)) ^ (B + 1) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) ht B) (by positivity)
        (by positivity)
    _ ≤ _ := small_power_le_growth hB (by omega) (by positivity) le_rfl

theorem gap_format (hB : 2 ≤ B) : 1 / (Λ B - 1) ≤ growth B := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  calc
    _ = 800 * (B : ℝ) := by unfold Λ margin; field_simp; ring
    _ ≤ _ := by exact_mod_cast (data_sizes hB).2.1

/-- The test degree is unchanged. -/
def tests (T : Tests ι m d) : Tests ι (m + 1) d where
  test j := S.pull (T.test j)
  degree_le j := (S.pull_degree _).trans (T.degree_le j)

variable [Fintype ι] (G : Chain A l m B)

include G in
theorem in_extension {z : ι → ℂ} (hz : z ∈ S.source.P (Λ B)) : S.chart z ∈ A.P l :=
  A.K_subset_P (by linarith [extension_room S.size G.enlarged G.gap_le, margin_pos S.size])
    (A.P_subset_K _ (S.chart_room hz).1)

def rules (j : ι) : Fin (m + 1) → Poly ι (m + 1) :=
  Fin.cons (S.reciprocalRule j) (fun h => S.factor j * S.pull (G.rule j h))

theorem entries_ode {z : ι → ℂ} (hz : z ∈ S.source.P (Λ B)) (j : ι) :
    ∀ h, S.source.D j (fun y => S.entries G.val y h) z =
      onGraph (S.rules G j h) (S.entries G.val) z := by
  have hu := (S.chart_room hz).2.1
  have hx := S.in_extension G hz
  rw [Fin.forall_fin_succ]
  constructor
  · simp only [entries, Fin.cons_zero, rules]
    rw [S.D_invU j z hu]
    by_cases hj : j = S.i <;> simp [onGraph, entries, reciprocalRule, hj]
  · intro h
    simp only [rules, Fin.cons_succ]
    have hd := differentiableAt_pi.mp (G.holomorphic _ hx) h
    have he := S.chart_D j (fun x => G.val x h) z hd hu
    rw [G.ode _ hx, ← S.pull_eval] at he
    by_cases hj : j = S.i
    · simpa [onGraph, entries, factor, hj] using he
    · by_cases hk : j ∈ A.euler <;> simpa [onGraph, entries, factor, hj, hk] using he

/-- The resolution of a strip leaves the dimension fixed, deletes
one Euler coordinate and adds one chain entry. -/
def chain : Chain S.source (Λ B) (m + 1) (growth B) := by
  have hB := S.size
  have h3 := (data_sizes hB).2.2.1
  have hlen := G.length_le
  refine {
    format_ge := hB.trans (le_growth B)
    dim_le := G.dim_le.trans (le_growth B)
    length_le := by omega
    enlarged := Λ_gt hB
    gap_le := gap_format hB
    val := S.entries G.val
    rule := S.rules G
    holomorphic := ?_
    bounded := ?_
    degree_le := ?_
    norm_le := ?_
    ode := fun z hz j => S.entries_ode G hz j
  }
  · intro z hz
    rw [differentiableAt_pi, Fin.forall_fin_succ]
    simp only [entries, Fin.cons_zero, Fin.cons_succ]
    exact ⟨S.invU_diff _ (S.chart_room hz).2.1, fun h =>
      (differentiableAt_pi.mp (G.holomorphic _ (S.in_extension G hz)) h).comp z
        (S.chart_diff z)⟩
  · intro z hz
    rw [Fin.forall_fin_succ]
    simp only [entries, Fin.cons_zero, Fin.cons_succ]
    exact ⟨(S.chart_room hz).2.2.le.trans (by exact_mod_cast (show 3 ≤ growth B by omega)),
      fun h => (G.bounded _ (S.in_extension G hz) h).trans (Nat.cast_le.mpr (le_growth B))⟩
  · intro j
    rw [Fin.forall_fin_succ]
    simp only [rules, Fin.cons_zero, Fin.cons_succ]
    refine ⟨(S.reciprocal_degree j).trans (by omega), fun h => ?_⟩
    exact (totalDegree_mul _ _).trans
      ((add_le_add (S.factor_degree j) ((S.pull_degree _).trans (G.degree_le j h))).trans
        (by omega))
  · intro j
    rw [Fin.forall_fin_succ]
    simp only [rules, Fin.cons_zero, Fin.cons_succ]
    exact ⟨(S.reciprocal_norm j).trans (by exact_mod_cast hB.trans (le_growth B)),
      fun h => S.rule_norm _ _ (G.degree_le j h) (G.norm_le j h)⟩

theorem chain_system (T : Tests ι m d) :
    (S.chain G).system (S.tests T) = G.system T ∘ S.chart := by
  funext z j
  exact S.pull_eval _ _ _

end

end SharpLN.Annular.Strip
