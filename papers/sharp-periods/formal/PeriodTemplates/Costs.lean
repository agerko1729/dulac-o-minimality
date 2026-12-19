module

public import PeriodTemplates.Family

@[expose] public section

/-!
# Costs of the graph and convergence after substitution
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Counts Set

namespace Family

variable {b a m N r A : ℕ} (Z : Family b a m N r)

def Price (K : ℕ) : Prop :=
  Psi (b+1) Z.graph K ((K+3)*(Z.degree+K+2)^cadExponent (b+a+r)) ∧
  Psi b Z.locus K ((K+3)*(Z.degree+K+2)^cadExponent (b+a+r))

attribute [local irreducible] upper levelZero

theorem price (hA : upper 255 N ≤ A) : Z.Price A := by
  have hh := Z.dimension
  have hu := initial 254 N
  have hb : b+a+3 ≤ upper 254 N := by omega
  have hd : upper 254 N + (b+a+3) ≤ A :=
    (Counts.append (k := 254) (j := 1) ((start le_rfl).add (start hb))).trans hA
  have hp := Z.pathwise (A := A) (by omega) (by omega)
  have hg : Psi (b+1) Z.graph A ((A+3)*(Z.degree+A+2)^cadExponent (b+a+r)) := by
    rw [Z.graph_eq]
    apply branch_cost (Nat.le_add_right (b+a) r) (listBound_of_budget Z.tests)
      (p := ∅) _ (by decide) (by omega) Z.cut hp
    exact ⟨by simp,by simp⟩
  refine ⟨hg,?_⟩
  rw [Z.locus_eq]
  apply Formula.project_many
  exact hg

theorem elementary : Z.Price (upper 255 N) := Z.price le_rfl

theorem stated : Z.Price (periodFormat N) := Z.price (Counts.budget (by omega))

end Family

end SharpPeriods.Templates
