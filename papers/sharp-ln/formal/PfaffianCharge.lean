module

public import GlobalRule
public import NoUniformCharge
public import ChargedCrossings
public import SharpLN.MainTheorem

/-! # A local charge fails even with fixed domains and individual global definability -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed
open SharpLN.Filtration SharpLN.Model

/-- The same interval serves as domain and attained image. Both full
graphs belong to the LN-exponential structure. In every sharp filtration
the restricted rules cost at most (50,1). For any proposed cost pair,
the full rule and the solution can both exceed it in the same example. -/
def ChargeObstruction : Prop :=
  (∃ A E U', SharpFiltration A E U') ∧
  ∀ (A : Assignment) (E U' : ℕ → ℕ), SharpFiltration A E U' →
    ∀ F D : ℕ, ∃ n : ℕ, 2 ≤ n ∧
      f n '' G = G ∧ AnalyticOnNhd ℝ (f n) G ∧ AnalyticOnNhd ℝ (rule n) G ∧
      (∀ x ∈ G, HasDerivAt (f n) (rule n (f n x)) x) ∧
      (∃ k d, A 2 (functionGraph G (rule n)) k d) ∧
      (∃ k d, A 2 (functionGraph G (f n)) k d) ∧
      A 2 (functionGraph U (rule n)) 50 1 ∧
      ¬ A 2 (functionGraph G (rule n)) F D ∧ ¬ A 2 (functionGraph G (f n)) F D

theorem charge_obstruction : ChargeObstruction := by
  refine ⟨SharpLN.sharp_ln_exp,fun A E U' hA F D => ?_⟩
  let n := 9 * (D+8)^E (F+2) + 2 * (D + line.totalDegree + 2)^E F + 2
  have hn : 2 ≤ n := by omega
  obtain ⟨he,ha,hd⟩ := scalar hn
  refine ⟨n,hn,he,ha,analytic_rule hn,hd,
    (hA.exhaustive _ _).mpr (rule_definable hn),
    (hA.exhaustive _ _).mpr (solution_definable hn),
    local_charge hA (disc_rule hn),fun h => ?_,fun h => ?_⟩
  · have := full_rule_bound hA hn h
    omega
  have := solution_bound hA hn h
  omega

end Pfaffian.Fixed
