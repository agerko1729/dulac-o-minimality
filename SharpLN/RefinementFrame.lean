module

public import SharpLN.RefinedBoxes
public import SharpLN.FrameComposition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Chain data of a diagonal refinement

The maps are affine with nonzero slope. Only the Euler
multipliers at annular ends are nonconstant. Their
quadratic rules are independent of the centers.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Axis}
  {D β R h : ℝ} (T : Box e D)

def slopeMap (β : ℝ) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => (T i).slope β • ContinuousLinearMap.proj i

omit [DecidableEq ι] in
theorem derivative (z : ι → ℂ) : HasFDerivAt (apply T β) (slopeMap T β) z := by
  apply hasFDerivAt_pi.mpr
  intro i
  let π : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hd := ((T i).derivative (β := β) (π z)).hasFDerivAt.comp z π.hasFDerivAt
  have he : (ContinuousLinearMap.toSpanSingleton ℂ ((T i).slope β)).comp
      (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ) = (T i).slope β • ContinuousLinearMap.proj i := by
    ext; simp [mul_comm]
  unfold π at hd
  rw [he] at hd
  exact hd

omit [DecidableEq ι] in
theorem regular (hβ : 0 < β) (z : ι → ℂ) : Function.Bijective (fderiv ℂ (apply T β) z) := by
  rw [(derivative T z).fderiv]
  have hi : Function.Injective (slopeMap T β).toLinearMap := by
    intro x y he
    funext i
    exact mul_left_cancel₀ ((T i).slope_ne hβ) (congrFun he i)
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

def index (ι : Type*) [Fintype ι] : ι ⊕ ι ≃ Fin (Fintype.card (ι ⊕ ι)) := Fintype.equivFin _

def entry (β : ℝ) (z : ι → ℂ) : ι ⊕ ι → ℂ
  | .inl i => apply T β z i
  | .inr i => (T i).multiplier β (z i)

def entries (β : ℝ) (z : ι → ℂ) := entry T β z ∘ (index ι).symm

omit [DecidableEq ι] in
@[simp] theorem entries_index (z : ι → ℂ) (i : ι ⊕ ι) : entries T β z (index ι i) = entry T β z i := by
  simp [entries]

abbrev Ring (ι : Type*) [Fintype ι] := Poly ι (Fintype.card (ι ⊕ ι))

def variableAt (i : ι ⊕ ι) : Ring ι := X (.inr (index ι i))

def rule (i : ι) : ι ⊕ ι → Ring ι
  | .inl j => if i = j then
      variableAt (.inr j) * if (e j).isSome then variableAt (.inl j) else 1 else 0
  | .inr j => if i = j ∧ (T j).pole then C (-1) * variableAt (.inr j) ^ 2 else 0

theorem rule_degree (i : ι) (j : ι ⊕ ι) : (rule T i j).totalDegree ≤ 2 := by
  cases j with
  | inl j =>
    simp only [rule, variableAt]
    split_ifs
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
    · simp
  | inr j =>
    simp only [rule, variableAt]
    split
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by simp)
    · simp

theorem rule_norm (i : ι) (j : ι ⊕ ι) : norm₁ (rule T i j) ≤ 1 := by
  cases j with
  | inl j =>
    simp only [rule, variableAt]
    split_ifs
    · exact (norm₁_mul_le _ _).trans (by simp)
    · simp
    · simp
  | inr j =>
    simp only [rule, variableAt]
    split
    · refine (norm₁_mul_le _ _).trans ?_
      rw [norm₁_C, norm_neg, norm_one, one_mul]
      exact (norm₁_pow_le _ _).trans (by simp)
    · simp

/-- Quantitative conditions for the new log buffer and for the
elementary frame chart. -/
structure Budget (ι : Type*) [Fintype ι] (D β R h : ℝ) (B : ℕ) : Prop where
  deep : 0 < D
  positive : 0 < β
  small : β ≤ 1 / 4
  outer : 1 + 2 * β < R
  inner : 1 < R * (1 - 2 * β)
  margin : 0 < h
  log_le : h ≤ 1
  buffer_le : Real.exp h ≤ 2
  gap : 1 / (Real.exp h - 1) ≤ B
  dimension : Fintype.card ι + Fintype.card ι ≤ B
  size : 2 ≤ B
  target : R ≤ B

variable {B : ℕ} (L : Budget ι D β R h B)

omit [DecidableEq ι] in
include L in
theorem lands : Set.MapsTo (apply T β) ((source T).P (Real.exp h)) ((product e).P R) :=
  fun _ hz => within T L.deep L.positive.le L.outer L.inner (image T L.positive L.log_le L.buffer_le hz)

private theorem pole_source {J : Axis} (X : Map D J) (hp : X.pole) : X.source = none := by
  cases X <;> simp_all [Map.pole, Map.source]

include L in
theorem equation {z : ι → ℂ} (hz : z ∈ (source T).P (Real.exp h)) (i : ι) (j : ι ⊕ ι) :
    (source T).D i (fun x => entry T β x j) z = onGraph (rule T i j) (entries T β) z := by
  have hv (j : ι) := (T j).frame L.positive.le L.small ((hz.1 j).trans_le L.buffer_le)
  have hw : (source T).frame z i = weight (T i).source (z i) := frame _ z i
  change (source T).frame z i * partialD (fun x => entry T β x j) z i = _
  rw [hw]
  rcases j with j | j
  · by_cases he : i = j
    · subst j
      simp only [rule, ↓reduceIte, partialD, entry, apply, Function.update_self,
        ((T i).derivative (z i)).deriv]
      by_cases hi : (e i).isSome <;>
        simpa [onGraph, variableAt, entry, apply, weight, hi] using (hv i).2.1
    · simp only [partialD, entry, apply, Function.update_of_ne (Ne.symm he),
        rule, ite_eq_right he, onGraph, map_zero, deriv_const, mul_zero]
  · by_cases he : i = j
    · subst j
      have hd := (hv i).2.2.deriv
      simp only [partialD, entry, Function.update_self, hd]
      by_cases hi : (T i).pole
      · have hs := pole_source (T i) hi
        simp [onGraph, variableAt, rule, entry, weight, hi, hs]
      · simp [hi, rule, onGraph]
    · simp [partialD, entry, Function.update_of_ne (Ne.symm he), rule, onGraph, he]

def chain : Chain (source T) (Real.exp h) (Fintype.card (ι ⊕ ι)) B where
  format_ge := L.size
  dim_le := by have := L.dimension; omega
  length_le := by simpa using L.dimension
  enlarged := Real.one_lt_exp_iff.mpr L.margin
  gap_le := L.gap
  val := entries T β
  rule i j := rule T i ((index ι).symm j)
  holomorphic z hz := by
    apply differentiableAt_pi.mpr
    intro q
    change DifferentiableAt ℂ (fun x => entry T β x ((index ι).symm q)) z
    cases (index ι).symm q with
    | inl i => exact differentiableAt_pi.mp (derivative T z).differentiableAt i
    | inr i =>
      have h := ((T i).frame L.positive.le L.small ((hz.1 i).trans_le L.buffer_le)).2.2
      exact h.differentiableAt.comp z (show DifferentiableAt ℂ (fun x : ι → ℂ => x i) z from
        differentiableAt_apply _ _)
  bounded z hz q := by
    change ‖entry T β z ((index ι).symm q)‖ ≤ B
    cases (index ι).symm q with
    | inl i => exact ((lands T L hz).1 i).le.trans L.target
    | inr i =>
      exact ((T i).frame L.positive.le L.small ((hz.1 i).trans_le L.buffer_le)).1.trans
        (by exact_mod_cast (show 1 ≤ B by have := L.size; omega))
  degree_le i q := (rule_degree T i _).trans L.size
  norm_le i q := (rule_norm T i _).trans (by exact_mod_cast (show 1 ≤ B by have := L.size; omega))
  ode z hz i j := equation T L hz i _

def chart {l : ℝ} (hl : R < l) :
    FrameChart (source T) (Real.exp h) ((product e).P l) (product e).frame
      (Fintype.card (ι ⊕ ι)) B where
  chain := chain T L
  map := apply T β
  coord i := index ι (.inl i)
  entry z i := entries_index T z (.inl i)
  into _ hz := (product e).K_subset_P hl ((product e).P_subset_K _ (lands T L hz))
  multiplier i j := if i = j then variableAt (.inr i) else 0
  degree_le _ _ := by split <;> simp [variableAt]; have := L.size; omega
  norm_le _ _ := by
    split <;> simp [variableAt]
    have := L.size
    omega
  frame_eq z hz i j := by
    have he := equation T L hz i (.inl j)
    change (source T).D i (fun x => apply T β x j) z = _ at he
    rw [he, frame]
    by_cases h : i = j
    · subst j
      by_cases hi : (e i).isSome <;> simp [onGraph, chain, entry, rule, variableAt, weight, hi]
    · simp [rule, onGraph, h]

end

end SharpLN.Annular.Refinement
