module

public import DiscBudget
public import DiagonalCost
public import SharpLN.SharpStatement

/-! # The cost obstruction in any sharp LN-exponential filtration -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN.LN SharpLN.Filtration SharpLN.Model

variable {A : Assignment} {E U' : ℕ → ℕ}

theorem local_charge (hA : SharpFiltration A E U') {q : ℝ → ℝ} (hq : DiscRule q) :
    A 2 (functionGraph U q) 50 1 := by
  obtain ⟨F,hf,he⟩ := local_budget hq
  obtain ⟨u,hu,hk⟩ := OriginalCost.graph_of_budget hf
  rw [← he]
  exact hA.monotone _ _ _ _ _ _ (hA.ln 1 _ _ _ _ hu.atMost) (by omega) le_rfl

/-- A common graph cost would bound all finite diagonal sets, since the
second test is fixed and the projection does not change either index. -/
theorem solution_bound (hA : SharpFiltration A E U') {n F D : ℕ} (hn : 2 ≤ n)
    (h : A 2 (functionGraph G (f n)) F D) :
    2*n-1 ≤ 2 * (D + line.totalDegree + 2)^E F := by
  let formats : Fin 2 → ℕ := fun _ => F
  let degrees : Fin 2 → ℕ := ![D,line.totalDegree]
  have ht (i) : A 2 (tests n i) (formats i) (degrees i) := by
    fin_cases i
    · exact h
    exact hA.monotone _ _ _ _ _ _ (hA.polynomial 2 line) (hA.arity _ _ _ _ h) le_rfl
  have hi := (hA.finite 2 2 (tests n) formats degrees (by decide) ht).2
  have hu := hA.unary _ _ _ (hA.projection 1 _ _ _ hi)
  rw [trace_diagonal] at hu
  obtain ⟨hf,hc⟩ := diagonal_count hn
  simpa [hc,degrees,formats,Fin.sum_univ_two,Finset.sup_const Finset.univ_nonempty] using
    partition_card hf hu

end Pfaffian.Fixed
