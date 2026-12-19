module

public import PeriodConnection.Parameter
public import PeriodConnection.Independence

@[expose] public section

/-!
# Polynomial determinants and Cramer numerators

An entry bound a costs at most n a for an n by n minor.
Cramer's rule replaces just one column. The same estimate
holds for the numerator if the right-hand side has that bound.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


namespace Param

variable {σ ι : Type} [Fintype ι] [DecidableEq ι] {M : Input σ → Matrix ι ι ℝ}
  {a : ℕ}

theorem det (hm : ∀ i j, Param (fun z => M z i j) a) :
    Param (fun z => (M z).det) (Fintype.card ι * a) := by
  simp only [Matrix.det_apply']
  apply Param.sum
  intro t _
  apply Param.scale
  simpa only [card_univ] using
    Param.prod univ (fun i _ => hm (t i) i)

theorem cramer (hm : ∀ i j, Param (fun z => M z i j) a) {x : Input σ → ι → ℝ}
    (hx : ∀ i, Param (fun z => x z i) a) (j : ι) :
    Param (fun z => (M z).cramer (x z) j) (Fintype.card ι * a) := by
  simp only [Matrix.cramer_apply]
  refine det (fun i k => ?_)
  by_cases h : k = j
  · subst k
    simpa using hx i
  · simpa [Matrix.updateCol_apply, h] using hm i k

end Param

end SharpPeriods.Connection
