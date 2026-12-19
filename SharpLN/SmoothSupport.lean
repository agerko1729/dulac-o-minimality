module

public import SharpLN.SmoothTangency
public import SharpLN.SmoothClosure
public import SharpLN.SmoothTransfer

@[expose] public section

/-!
# Effective supports from smooth real cell decomposition

The closure of the tangent labels has a primitive-recursive
sign budget. The ordinary endpoint construction may therefore
use this route without a multiplicity bound.
-/

namespace SharpLN.SmoothSA

open MvPolynomial FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

def tangencyCost (a : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (D : ℕ) :=
  peak (closeCost e) (D + labelCost a (D+D))

theorem tangencyCost_primrec {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ} (ha : Primrec a) (he : Primrec₂ e) :
    Primrec (tangencyCost a e) :=
  (peak_primrec (closeCost_primrec he)).comp
    (Primrec.nat_add.comp .id ((labelCost_primrec ha).comp (Primrec.nat_add.comp .id .id)))

theorem tangency_of_decomposition {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    (ha : SmoothCover a) (he : Eliminate e) : TangencyBound (tangencyCost a e) := by
  intro σ ι _ _ D V p hσ hι hd hp
  let Z := {x | ∀ i, MvPolynomial.eval x (p i) = 0}
  let f := (Fintype.equivFin σ).symm
  let S := (reindex f).symm ⁻¹' Z
  have hZ : SignBudget id Z (D+D) := budget_mono (budget_zero p hp) (by omega)
  have hS : SignBudget id S (D+D) :=
    budget_affine hZ (fun i => X (f.symm i)) (by simp) fun _ _ => eval_X _
  have hV (j) : (relabel f V j).totalDegree ≤ D+D :=
    (totalDegree_rename_le _ _).trans ((hd _).trans (Nat.le_add_right _ _))
  obtain ⟨C,hC⟩ := labeled_of_smooth ha (by omega) hV hS
  refine transfer_cover f V C (budget_mono (he.closure hC) ?_)
  exact le_peak _ (by omega) (by omega)

end
end SharpLN.SmoothSA
