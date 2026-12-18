module

public import SharpLN.FramePullbacks
public import SharpLN.VariableProducts
import Mathlib.Tactic.Linarith

/-!
# Radius presentations on a product chart

The recursive budget charges the extended outer and inner
radii on the extended prefix. Their representations pull
back individually, with unchanged output degree.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {n c t k : ℕ} {C : Cell n} {δ : ℝ}

theorem FunctionBudget.extended_presentation {f : Space n → ℂ}
    (hf : FunctionBudget (C.extend δ) c f t) (h : t ≤ k)
    (hp : 0 < δ) (hl : δ < 1) (hgap : 1 / (1 - δ) ≤ k) :
    ∃ (N : ℕ) (G : Chain (C.extend δ) N) (P : MvPolynomial (Fin N) ℂ),
      G.Budget k ∧ P.totalDegree ≤ k ∧ norm₁ P ≤ k ∧
      ∀ z ∈ (C.extend δ).domain, f z = eval (G.value z) P := by
  have htk : (t : ℝ) ≤ k := Nat.cast_le.mpr h
  by_cases hn : n = 0
  · subst n
    cases C
    simp only [FunctionBudget, ↓reduceIte] at hf
    let G : Chain (Cell.nil.extend δ) 0 := {
      value := fun _ => Fin.elim0
      rule := Fin.elim0
      supBound := 0
      sup_nonneg := le_rfl
      bounded := fun _ _ i => i.elim0
      analytic := fun _ _ i => i.elim0
      eqn := fun _ _ i => i.elim0
    }
    refine ⟨0, G, MvPolynomial.C (f 0), ⟨hp, hl, hgap, by simp [Chain.weight, G]⟩, by simp,
      by simpa using (hf 0 (Set.mem_univ _)).trans htk, ?_⟩
    intro z _
    rw [eval_C, Subsingleton.elim z 0]
  · rw [FunctionBudget, ite_eq_right hn] at hf
    obtain ⟨N, G, P, he, hc⟩ := hf
    have hnrm := norm₁_nonneg P
    have hw := G.sup_nonneg.trans G.sup_le_weight
    have hdeg := Nat.cast_nonneg (α := ℝ) P.totalDegree
    have hc' := Nat.cast_nonneg (α := ℝ) c
    refine ⟨N, G, P, ⟨hp, hl, hgap, by linarith⟩, ?_, by linarith, he⟩
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Annular.Product ι} {l : ℝ}
  {p B : ℕ} (U : Annular.FrameChart A l (C.extend δ).domain (C.extend δ).frame p B)

open Annular (FrameChart)

theorem FunctionBudget.on_product {f : Space n → ℂ} (hf : FunctionBudget (C.extend δ) c f t)
    (h : t ≤ k) (hp : 0 < δ) (hl : δ < 1) (hgap : 1 / (1 - δ) ≤ k) :
    ∃ (m : ℕ) (G : Annular.Chain A l m (FrameChart.format B k)) (Q : Annular.Poly ι m),
      Q.totalDegree ≤ k ∧ norm₁ Q ≤ k ∧
      ∀ z ∈ A.P l, f (U.map z) = Annular.onGraph Q G.val z := by
  obtain ⟨m, H, Q, hH, hd, hn, he⟩ := hf.extended_presentation h hp hl hgap
  let G := Annular.fromOriginal H hH
  let P := statePoly (n := n) Q
  refine ⟨_, U.pull G, FrameChart.subst U.right P,
    (FrameChart.degree_subst_le _ _).trans ((statePoly_degree _).trans hd),
    (FrameChart.norm_subst_le _ _).trans ((statePoly_norm _).trans hn), ?_⟩
  intro z hz
  rw [U.pull_output, he _ (U.into hz)]
  exact (statePoly_eval _ _ _).symm

end

end SharpLN.LN

namespace SharpLN.Walls.Radii

open LN

variable {n t k : ℕ} {C : Cell n} {δ : ℝ} (R : Radii n)

theorem budgets (h : ((C.snoc R.fiber).extend δ).budget t) (ht : t ≤ k) :
    ∃ c ≤ k, (C.extend δ).budget c ∧
      (∃ j ≤ k, FunctionBudget (C.extend δ) c (fun z => R.outer z / (δ : ℂ)) j) ∧
      (R.annulus → ∃ i ≤ k, FunctionBudget (C.extend δ) c (fun z => (δ : ℂ) * R.inner z) i) := by
  obtain ⟨_, c, u, hc, hu, he⟩ := h
  refine ⟨c, by omega, hc, ?_⟩
  by_cases ha : R.annulus
  · simp only [fiber, ite_eq_left ha, Fiber.extend, Fiber.budget] at hu
    obtain ⟨i, j, hi, hj, hcost⟩ := hu
    exact ⟨⟨j, by omega, hj⟩, fun _ => ⟨i, by omega, hi⟩⟩
  · simp only [fiber, ite_eq_right ha, Fiber.extend, Fiber.budget] at hu
    exact ⟨⟨u, by omega, hu⟩, fun h => (ha h).elim⟩

end SharpLN.Walls.Radii
