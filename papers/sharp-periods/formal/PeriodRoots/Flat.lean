module

public import PeriodRoots.Weights
public import PeriodDlog.Closed
public import PeriodDlog.Family

@[expose] public section

/-!
# Flatness of the moving-root equations

Coordinate matrices commute at each regular point. This
suffices for flatness because the underlying one-forms
are closed logarithmic differentials.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Set Matrix SharpPeriods.Horizontal

variable {r : ℕ} (z : Space (r+1))

theorem single (j : Fin (r+1)) : differential z (Pi.single j 1) = left r j z := by
  simp [differential,combine,Pi.single_apply,ite_smul]

theorem root_matrix (i : Fin r) :
    left r i.castSucc z = (1/2 : ℂ) • gaudin (Fin.init z) i := by
  rw [← single, gaudin_eq]
  simp [Pi.single_apply, scalar, ite_smul, Ne.symm (Fin.castSucc_ne_last i)]

theorem last_matrix : left r (Fin.last r) z = ((z (Fin.last r))⁻¹ * (-1/2 : ℂ)) • (1 : Mat r) := by
  rw [← single, gaudin_eq]
  simp [scalar, Fin.castSucc_ne_last]

theorem commuting (hz : z ∈ (forms r).base) (i j : Fin (r+1)) :
    Commute (left r i z) (left r j z) := by
  have hh := ((base_iff z).mp hz).2
  have he (k : Fin (r+1)) : Commute (left r (Fin.last r) z) (left r k z) := by
    rw [last_matrix]
    exact (Commute.one_left _).smul_left _
  refine Fin.lastCases (he _) (fun a => ?_) i
  refine Fin.lastCases (he _).symm (fun b => ?_) j
  rw [root_matrix,root_matrix]
  exact ((commute hh a b).smul_left _).smul_right _

theorem flat (r : ℕ) : Horizontal.Flat (left r) (forms r).base :=
  (forms r).flat_of_commute (residues r) (fun z hz => commuting z hz)

def system (r : ℕ) : Ordinary (r+1) r := (forms r).ordinary (residues r) (flat r)

theorem global_cost {k d b : ℕ} (I : AlgebraicChart.Input k (r+1) d b) (hb : tests r ≤ b)
    (hz : MapsTo (AlgebraicChart.baseMap I.map) I.source (forms r).base) (v a : ℕ) :
    ∃ f e, ∀ (Q : Pairing k r v a) (X : RealSpace k → Space r),
      Q.regular I.source → (system r).RealSolution I.source (AlgebraicChart.baseMap I.map) X →
        Boxes.Psi _ (Boxes.valueGraph I.source (Q.value X)) f e :=
  Dlog.Forms.graph_cost (residues r) (flat r) hermitian I hb hz v a

end SharpPeriods.Roots
