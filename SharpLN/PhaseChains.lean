module

public import SharpLN.PhaseDifferentials
public import SharpLN.ReflectedChains
public import SharpLN.StripChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The coupled LN chain on a phase chart

Each sign contributes one exponential per Euler coordinate and one
copy of the input chain. The negative copy has conjugate rules.
Both copies use the same independent variables. The cut radius
occurs only in a bounded constant polynomial.
-/

namespace SharpLN.Annular.Phase

open SharpLN.Polynomial SharpLN.AnnularRecursion MvPolynomial
open Strip (β Λ)

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {B m : ℕ} {i : ι}
  (S : Phase A B i)

abbrev Slot (A : Product ι) (m : ℕ) := Bool × (↥A.euler ⊕ Fin m)

def chainLength (A : Product ι) (m : ℕ) : ℕ := 2 * (A.euler.card + m)

def index (A : Product ι) (m : ℕ) : Slot A m ≃ Fin (chainLength A m) :=
  Fintype.equivFinOfCardEq (by simp [chainLength, Slot])

abbrev NewPoly (A : Product ι) (i : ι) (m : ℕ) := Poly (CutVar i) (chainLength A m)

def affine (c a : ℂ) (k : CutVar i) : NewPoly A i m :=
  C c + C a * X (.inl k)

omit [DecidableEq ι] in
private theorem affine_degree (c a : ℂ) (k : CutVar i) :
    (affine (A := A) (m := m) c a k).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))

omit [DecidableEq ι] in
private theorem affine_norm (c a : ℂ) (k : CutVar i) :
    norm₁ (affine (A := A) (m := m) c a k) ≤ ‖c‖ + ‖a‖ :=
  (norm₁_add_le _ _).trans (add_le_add (by simp) ((norm₁_mul_le _ _).trans (by simp)))

def vPoly (j : ι) : NewPoly A i m :=
  if h : j = i then C (‖S.y i‖ : ℂ)
  else if j ∈ A.euler then affine 0 (phaseRadius B) (.inr ⟨j, h⟩)
  else affine (S.y j).im (β B) (.inr ⟨j, h⟩)

private theorem vPoly_degree (j : ι) : (S.vPoly (m := m) j).totalDegree ≤ 1 := by
  unfold vPoly
  split
  · simp
  · split <;> exact affine_degree _ _ _

private theorem vPoly_eval (j : ι) (z : CutVar i → ℂ) (e : Fin (chainLength A m) → ℂ) :
    eval (Sum.elim z e) (S.vPoly j) = S.V z j := by
  unfold vPoly V
  split
  · simp
  · split <;> simp [affine]

theorem norm_beta (hB : 2 ≤ B) : ‖(β B : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Strip.β_pos hB).le]
  unfold β
  linarith [margin_small hB]

private theorem radius_le (hB : 2 ≤ B) : phaseRadius B ≤ 2 := by
  unfold phaseRadius
  linarith [margin_small hB]

private theorem vPoly_norm (j : ι) : norm₁ (S.vPoly (m := m) j) ≤ 3 := by
  have hr := radius_le S.size
  unfold vPoly
  split
  · rw [norm₁_C, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    linarith [S.hy.1 i]
  · split
    · refine (affine_norm _ _ _).trans ?_
      rw [norm_zero, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (radius_ge S.size))]
      linarith
    · refine (affine_norm _ _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [S.hy.1 j, Complex.abs_im_le_norm (S.y j), norm_beta S.size]

/-- The coordinate substitution into an original polynomial, for either sign. -/
def column (p : Bool) : ι ⊕ Fin m → NewPoly A i m
  | .inl j => if h : j ∈ A.euler then S.vPoly j * X (.inr (index A m (p, .inl ⟨j, h⟩)))
    else affine (S.y j).re (β B) (.inl j) + C (signI p) * S.vPoly j
  | .inr h => X (.inr (index A m (p, .inr h)))

def pull (p : Bool) (q : Poly ι m) : NewPoly A i m := q.eval₂ C (S.column p)

theorem pull_degree (p : Bool) (q : Poly ι m) :
    (S.pull p q).totalDegree ≤ q.totalDegree * 2 := by
  apply degree_subst
  intro k
  cases k with
  | inr h => simp [column]
  | inl j =>
    have hv := S.vPoly_degree (m := m) j
    simp only [column]
    split
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X]
      omega
    · refine (totalDegree_add _ _).trans
        (max_le ((affine_degree _ _ _).trans (by omega)) ((totalDegree_mul _ _).trans ?_))
      rw [totalDegree_C, zero_add]
      omega

theorem pull_norm (p : Bool) (q : Poly ι m) :
    norm₁ (S.pull p q) ≤ norm₁ q * 20 ^ q.totalDegree := by
  apply norm₁_subst_le _ _ (by norm_num)
  intro k
  cases k with
  | inr h => norm_num [column]
  | inl j =>
    have hv := S.vPoly_norm (m := m) j
    simp only [column]
    split
    · refine (norm₁_mul_le _ _).trans ?_
      rw [norm₁_X, mul_one]
      linarith
    · refine (norm₁_add_le _ _).trans ((add_le_add (affine_norm _ _ _) (norm₁_mul_le _ _)).trans ?_)
      rw [norm₁_C, norm_signI, one_mul, Complex.norm_real, Real.norm_eq_abs]
      linarith [S.hy.1 j, Complex.abs_re_le_norm (S.y j), norm_beta S.size, radius_le S.size]

private theorem factor_norm (hB : 2 ≤ B) (p : Bool) (k : CutVar i) :
    ‖factor A B p k‖ ≤ 1 := by
  cases k <;> simp only [factor] <;> split <;>
    simp only [norm_mul, norm_signI, norm_one, one_mul, le_refl, norm_beta hB]

theorem scaled_norm (p : Bool) (q : Poly ι m) (k : CutVar i)
    (hd : q.totalDegree ≤ B) (hn : norm₁ q ≤ B) :
    norm₁ (C (factor A B p k) * S.pull p q) ≤ growth B := by
  have hB := S.size
  have hb : (2 : ℝ) ≤ B := by exact_mod_cast hB
  calc
    _ ≤ ‖factor A B p k‖ * norm₁ (S.pull p q) := by
      exact (norm₁_mul_le _ _).trans_eq (by rw [norm₁_C])
    _ ≤ norm₁ (S.pull p q) := mul_le_of_le_one_left (norm₁_nonneg _) (factor_norm hB p k)
    _ ≤ norm₁ q * 20 ^ q.totalDegree := S.pull_norm p q
    _ ≤ (B : ℝ) * 20 ^ B :=
      mul_le_mul hn (pow_le_pow_right₀ (by norm_num) hd) (by positivity) (by positivity)
    _ ≤ (10 ^ 8 * (B : ℝ)) ^ (B + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith) B)
        (by positivity) (by positivity)
    _ ≤ _ := small_power_le_growth hB (by omega) (by positivity) le_rfl

variable [Fintype ι] {l : ℝ} (G : Chain A l m B)

def copy (p : Bool) : Chain A l m B := if p then G else G.reflect

def entries (z : CutVar i → ℂ) (h : Fin (chainLength A m)) : ℂ :=
  match (index A m).symm h with
  | (p, .inl j) => S.turn p z j.val
  | (p, .inr k) => (copy G p).val (S.chart p z) k

@[simp] theorem entries_turn (z : CutVar i → ℂ) (p : Bool) (j : ↥A.euler) :
    S.entries G z (index A m (p, .inl j)) = S.turn p z j.val := by simp [entries]

@[simp] theorem entries_copy (z : CutVar i → ℂ) (p : Bool) (k : Fin m) :
    S.entries G z (index A m (p, .inr k)) = (copy G p).val (S.chart p z) k := by simp [entries]

theorem pull_eval (p : Bool) (q : Poly ι m) (z : CutVar i → ℂ) :
    onGraph (S.pull p q) (S.entries G) z = onGraph q (copy G p).val (S.chart p z) := by
  let y := Sum.elim z (S.entries G z)
  have h (k : ι ⊕ Fin m) : eval y (S.column p k) =
      Sum.elim (S.chart p z) ((copy G p).val (S.chart p z)) k := by
    cases k with
    | inr k => simp [column, y]
    | inl j => by_cases hj : j ∈ A.euler <;>
        simp [column, y, chart, hj, vPoly_eval, U, center, affine]
  have he : (eval y).comp C = RingHom.id ℂ := by ext a; simp
  change eval y (eval₂ C (S.column p) q) = _
  rw [eval_eval₂, he, funext h, eval₂_id]
  rfl

def rules (k : CutVar i) (h : Fin (chainLength A m)) : NewPoly A i m :=
  match (index A m).symm h with
  | (p, .inl j) => C (if .inl j.val = k then signI p * β B else 0) * X (.inr h)
  | (p, .inr a) => C (factor A B p k) * S.pull p ((copy G p).rule (row k) a)

theorem entries_ode {z : CutVar i → ℂ} (hz : z ∈ S.source.P (Λ B))
    (k : CutVar i) (h : Fin (chainLength A m)) :
    S.source.D k (fun x => S.entries G x h) z = onGraph (S.rules G k h) (S.entries G) z := by
  obtain ⟨⟨p, j | a⟩, rfl⟩ := (index A m).surjective h
  · simp only [entries_turn, rules, Equiv.symm_apply_apply, onGraph, map_mul, eval_C, eval_X,
      Sum.elim_inr, turn_D]
  · have hx := S.in_extension G p hz
    have hd := differentiableAt_pi.mp ((copy G p).holomorphic _ hx) a
    have he := S.chart_D p z k (fun t => (copy G p).val t a) hd
    rw [(copy G p).ode _ hx, ← S.pull_eval G] at he
    simpa only [entries_copy, rules, Equiv.symm_apply_apply, onGraph, map_mul, eval_C] using he

/-- The exact length is twice the sum of the old length and the number of Euler coordinates. -/
def chain : Chain S.source (Λ B) (chainLength A m) (growth B) := by
  have hB := S.size
  have hdim := G.dim_le
  have hlen := G.length_le
  have hs := Finset.card_le_univ A.euler
  have h4 := (data_sizes hB).1
  refine {
    format_ge := hB.trans (le_growth B)
    dim_le := by rw [var_card]; omega
    length_le := by unfold chainLength; omega
    enlarged := Strip.Λ_gt hB
    gap_le := Strip.gap_format hB
    val := S.entries G
    rule := S.rules G
    holomorphic := ?_
    bounded := ?_
    degree_le := ?_
    norm_le := ?_
    ode := fun z hz k h => S.entries_ode G hz k h
  }
  · intro z hz
    apply differentiableAt_pi.mpr
    intro h
    obtain ⟨⟨p, j | a⟩, rfl⟩ := (index A m).surjective h
    · simp only [entries_turn]
      exact S.turn_diff _ _ _
    · simp only [entries_copy]
      have hd := differentiableAt_pi.mp ((copy G p).holomorphic _ (S.in_extension G p hz)) a
      exact hd.comp z (S.chart_diff p z)
  · intro z hz h
    obtain ⟨⟨p, j | a⟩, rfl⟩ := (index A m).surjective h
    · rw [entries_turn]
      exact (S.turn_norm p hz _).trans (by exact_mod_cast hB.trans (le_growth B))
    · rw [entries_copy]
      exact ((copy G p).bounded _ (S.in_extension G p hz) a).trans
        (Nat.cast_le.mpr (le_growth B))
  · intro k h
    obtain ⟨⟨p, j | a⟩, rfl⟩ := (index A m).surjective h
    · simp only [rules, Equiv.symm_apply_apply]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
      omega
    · simp only [rules, Equiv.symm_apply_apply]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have hd := (copy G p).degree_le (row k) a
      exact (S.pull_degree p _).trans (by omega)
  · intro k h
    obtain ⟨⟨p, j | a⟩, rfl⟩ := (index A m).surjective h
    · simp only [rules, Equiv.symm_apply_apply]
      refine (norm₁_mul_le _ _).trans ?_
      rw [norm₁_C, norm₁_X, mul_one]
      split
      · rw [norm_mul, norm_signI, one_mul]
        exact (norm_beta hB).trans (by exact_mod_cast (show 1 ≤ growth B by omega))
      · simp
    · simp only [rules, Equiv.symm_apply_apply]
      exact S.scaled_norm _ _ _ ((copy G p).degree_le _ _) ((copy G p).norm_le _ _)

end

end SharpLN.Annular.Phase
