module

public import SharpLN.RealChainCosts
public import SharpLN.LNChainMirror
public import SharpLN.LNProjectionRules
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Original LN graph costs of the real and imaginary parts

The input chains may take nonreal values. On the extended
real domain each coordinate of the chain splits into two
real graph generators, with a linear increase in budget.
-/

namespace SharpLN.LN.BoundedChains

open MvPolynomial

set_option autoImplicit false

noncomputable section

variable {n r K : ℕ} {C : Cell n} {δ : ℝ} (T : BoundedChains C δ r K)

def part (u : Bool) (i : Fin T.total) (z : Space n) :=
  Chain.part u (T.entry i z) (star (T.entry i (star z)))

theorem part_lift (u : Bool) (i : Fin T.total) (x : RealSpace n) :
    T.part u i (liftReal x) = (Chain.component u (T.entry i (liftReal x)) : ℂ) := by
  rw [part,star_lift,Chain.part_value]

theorem part_budget (u : Bool) (i : Fin T.total) :
    GraphBudget C δ (T.part u i) (4*K+3) := by
  refine ⟨T.pos,T.small,T.ordered,T.domainReal,fun x _ => by rw [part_lift]; rfl,
    K,3*K+3,T.cost,?_,by push_cast; linarith [T.gap]⟩
  let j := (Fintype.equivFin T.Entries).symm i
  let G := T.G j.1
  let H := G.mirror T.cost T.domainReal
  let p := Chain.projectionRule u j.2
  unfold FunctionBudget
  split
  · intro z hz
    have hs := Cell.star_mem T.cost T.domainReal hz
    have h₁ : ‖T.entry i z‖ ≤ K := (G.bounded _ hz _).trans (T.sup_le j.1)
    have h₂ : ‖T.entry i (star z)‖ ≤ K := (G.bounded _ hs _).trans (T.sup_le j.1)
    refine (Chain.part_bound _ _ _).trans ?_
    rw [norm_star]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K]
  · refine ⟨_,G.append H,p,fun z _ => ?_,?_⟩
    · exact (Chain.projection_eval u j.2 (G.value z) (H.value z)).symm
    have hg : G.weight ≤ K := T.weight j.1
    have hh : H.weight = G.weight := G.mirror_weight T.cost T.domainReal
    have hd : (p.totalDegree : ℝ) ≤ 1 := by exact_mod_cast Chain.projection_degree u j.2
    have hp : Polynomial.norm₁ p ≤ 2 := Chain.projection_norm u j.2
    push_cast
    linarith [G.append_weight H]

end

end SharpLN.LN.BoundedChains
