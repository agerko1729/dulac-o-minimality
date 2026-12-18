module

public import SharpLN.Formula
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The long-annulus formula on page 4

The real logarithm on the positive axis is expressed using the inverse
exponential graph. No holomorphic logarithm on the annulus is required.
-/

namespace SharpLN.Formula

open LN Filtration Set

set_option autoImplicit false

noncomputable section

/-- Test a binary predicate `G` at `(x,y)` and a polynomial at
`(x,y,log x,exp y)`. For a graph the value of `y` is forced. -/
def logExpTest (G : Set (RealSpace 2)) (Q : MvPolynomial (Fin 4) ℝ) : Set (RealSpace 1) :=
  {x | 0 < x 0 ∧ ∃ y, ![x 0, y] ∈ G ∧
    MvPolynomial.eval ![x 0, y, Real.log (x 0), Real.exp y] Q = 0}

private def coords (i j : Fin 4) : Fin 2 → Arg 4 := ![Sum.inl i, Sum.inl j]

private theorem coord_eval (i j : Fin 4) (u : RealSpace 4) :
    args (coords i j) u = ![u i, u j] := by
  funext l
  fin_cases l <;> rfl

private def tests (G : Set (RealSpace 2)) (Q : MvPolynomial (Fin 4) ℝ) : Expr 4 :=
  .both (.pred G (coords 0 1) 0)
    (.both (.pred expGraph (coords 2 0) 0) (.both (.pred expGraph (coords 1 3) 0) (.zero Q)))

private theorem tests_mem (G : Set (RealSpace 2)) (Q : MvPolynomial (Fin 4) ℝ)
    (u : RealSpace 4) : u ∈ (tests G Q).meaning ↔
      ![u 0, u 1] ∈ G ∧ u 0 = Real.exp (u 2) ∧ u 3 = Real.exp (u 1) ∧
      MvPolynomial.eval u Q = 0 := by
  simp [tests, Expr.meaning, coord_eval, zeros, expGraph]

private theorem test_projection (G : Set (RealSpace 2)) (Q : MvPolynomial (Fin 4) ℝ) :
    logExpTest G Q = front (by decide : 1 ≤ 4) '' (tests G Q).meaning := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, hp⟩
    let u : RealSpace 4 := ![x 0, y, Real.log (x 0), Real.exp y]
    refine ⟨u, (tests_mem _ _ _).mpr ⟨hy, (Real.exp_log hx).symm, rfl, hp⟩, ?_⟩
    funext i
    fin_cases i
    rfl
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hy, he, he', hp⟩ := (tests_mem G Q u).mp hu
    have hpos : 0 < u 0 := he.symm ▸ Real.exp_pos (u 2)
    have hlog : Real.log (u 0) = u 2 := by rw [he, Real.log_exp]
    have ht : ![u 0, u 1, Real.log (u 0), Real.exp (u 1)] = u := by
      rw [hlog, ← he']
      funext i
      fin_cases i <;> rfl
    refine ⟨hpos, u 1, hy, ?_⟩
    change MvPolynomial.eval ![u 0, u 1, Real.log (u 0), Real.exp (u 1)] Q = 0
    rwa [ht]

/-- An original unary LN graph gives the explicit pair on page 4.
The theorem is uniform over all such cells and uses no component bound. -/
theorem logExpTest_cost {C : Cell 1} {δ : ℝ} {g : Space 1 → ℂ} {k : ℕ}
    (hg : GraphBudget C δ g k) (Q : MvPolynomial (Fin 4) ℝ) :
    Cost (Atoms 0) 1 (logExpTest (graph C g) Q) (max 2 k + 5) (Q.totalDegree + 11) := by
  let p := tests (graph C g) Q
  have hk : 2 ≤ max 2 k := le_max_left _ _
  have ha : Expr.Admitted (Atoms 0) (max 2 k) p :=
    ⟨Expr.admits_ln hg _ hk (le_max_right _ _) hk, Expr.admits_exp _ hk,
      Expr.admits_exp _ hk, trivial⟩
  have hc := p.cost ha (show p.context ≤ 4 from le_rfl)
  have hd : p.degree = Q.totalDegree + 11 := by simp only [p, tests, Expr.degree]; omega
  rw [hd] at hc
  rw [test_projection]
  exact project_many (by decide : 1 ≤ 4) _ hc

/-- The quantified bound for this example, conditional on Theorem 1.2. -/
theorem logExpTest_bound (hb : LNExpBound) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ (C : Cell 1) (δ : ℝ) (g : Space 1 → ℂ) (k : ℕ), GraphBudget C δ g k →
        ∀ Q : MvPolynomial (Fin 4) ℝ,
          b₀ (logExpTest (graph C g) Q) ≤ ↑((Q.totalDegree + 13)^E (max 2 k + 5) : ℕ) := by
  obtain ⟨E, hp, hm, hc⟩ := hb
  exact ⟨E, hp, hm, fun _ _ _ _ h Q => hc _ _ _ _ (logExpTest_cost h Q)⟩

end

end SharpLN.Formula
