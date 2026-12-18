import Short.TailStatement
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! A fixed iterate of exp carries the whole line into the ray.
Normalizing there gives a global Abel coordinate which differs
from the given coordinate on the ray by just a constant. -/
noncomputable section
namespace Short.Tail
open Set Filter Function
open scoped Topology

variable {A : ℝ → ℝ} {a : ℝ}

/-- The identity at infinity propagates to the entire analytic ray. -/
theorem equation (ha : AnalyticOnNhd ℝ A (Ioi a))
    (he : ∀ᶠ x in atTop, A (Real.exp x) = A x + 1) :
    ∀ x, a < x → A (Real.exp x) = A x + 1 := by
  have hf : AnalyticOnNhd ℝ (fun x => A (Real.exp x)) (Ioi a) := by
    intro x hx
    have hp : a < Real.exp x := lt_trans hx (by linarith [Real.add_one_le_exp x])
    exact (ha _ hp).comp analyticAt_rexp
  have hg : AnalyticOnNhd ℝ (fun x => A x + 1) (Ioi a) :=
    fun x hx => (ha x hx).add analyticAt_const
  obtain ⟨c,hc⟩ := eventually_atTop.1 he
  let d := max a c + 1
  have hd : a < d := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hd' : c < d := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hnear : (fun x => A (Real.exp x)) =ᶠ[𝓝 d] fun x => A x + 1 := by
    filter_upwards [eventually_gt_nhds hd'] with x hx
    exact hc x hx.le
  exact fun x hx => hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioi hd hnear hx

private theorem gain (n : ℕ) (x : ℝ) : x + n ≤ Real.exp^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',Nat.cast_succ]
    linarith [Real.add_one_le_exp (Real.exp^[n] x)]

private theorem regular (n : ℕ) (x : ℝ) :
    AnalyticAt ℝ (Real.exp^[n]) x ∧ 0 < deriv (Real.exp^[n]) x := by
  induction n with
  | zero =>
    change AnalyticAt ℝ id x ∧ 0 < deriv id x
    exact ⟨analyticAt_id,by simp⟩
  | succ n ih =>
    rw [iterate_succ']
    refine ⟨analyticAt_rexp.comp ih.1,?_⟩
    rw [((Real.hasDerivAt_exp _).comp x ih.1.differentiableAt.hasDerivAt).deriv]
    exact mul_pos (Real.exp_pos _) ih.2

/-- A global normalized coordinate agreeing on the ray up to a constant. -/
theorem coordinate (ha : AnalyticOnNhd ℝ A (Ioi a))
    (hp : ∀ x, a < x → 0 < deriv A x)
    (he : ∀ᶠ x in atTop, A (Real.exp x) = A x + 1) :
    ∃ (B : ℝ → ℝ) (c : ℝ), (∀ x, AnalyticAt ℝ B x) ∧
      (∀ x, 0 < deriv B x) ∧ B 1 = 0 ∧ (∀ x, B (Real.exp x) = B x + 1) ∧
      ∀ x, a < x → A x = B x + c := by
  have he' := equation ha he
  have hit (n : ℕ) (x : ℝ) (hx : a < x) : A (Real.exp^[n] x) = A x + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a < Real.exp^[n] x := by
        linarith [gain n x,Nat.cast_nonneg (α:=ℝ) n]
      rw [iterate_succ_apply',he' _ hy,ih,Nat.cast_succ,add_assoc]
  obtain ⟨m,hm⟩ := exists_nat_gt a
  let n := m+1
  let E := Real.exp^[n]
  have hy (x : ℝ) : a < E x := by
    change a < Real.exp^[m+1] x
    rw [iterate_succ_apply]
    linarith [gain m (Real.exp x),Real.exp_pos x]
  let B := fun x => A (E x) - A (E 1)
  refine ⟨B, A (E 1)-n,?_,?_,sub_self _,?_,?_⟩
  · intro x
    exact ((ha _ (hy x)).comp (regular n x).1).sub analyticAt_const
  · intro x
    have hd := ((ha _ (hy x)).differentiableAt.hasDerivAt.comp x
      (regular n x).1.differentiableAt.hasDerivAt).sub_const (A (E 1))
    have hb : deriv B x = deriv A (E x) * deriv E x := hd.deriv
    rw [hb]
    exact mul_pos (hp _ (hy x)) (regular n x).2
  · intro x
    have hh : E (Real.exp x) = Real.exp (E x) :=
      (iterate_succ_apply Real.exp n x).symm.trans (iterate_succ_apply' Real.exp n x)
    dsimp only [B]
    rw [hh,he' _ (hy x)]
    ring
  · intro x hx
    have hh : A (E x) = A x + n := hit n x hx
    dsimp only [B]
    rw [hh]
    ring

end Short.Tail
