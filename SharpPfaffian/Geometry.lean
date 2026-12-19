module

public import SharpPfaffian.Geometry.Families
public import SharpPfaffian.Geometry.SignExtension

@[expose] public section

/-!
# Triangular graph geometry and analytic branches

Quantitative statements for open semialgebraic polynomial
systems, scalar extensions by partial rules, and the common
tower of locally triangular analytic systems.
-/

namespace SharpLN.Triangular

open LN Filtration Presentation Set Extension Tower

set_option autoImplicit false

noncomputable section

/-- Common stage, format and degree bounds for all attained
locally triangular analytic systems and their output tests. -/
def BranchClaims : Prop :=
  ∀ (L A : Assignment) (H : ℕ → ℕ), Sharp L A H → Primrec H →
    ∃ (T : System A) (u : ℕ → ℕ), Primrec u ∧ Monotone u ∧
      (∀ p n F D (G : Set (RealSpace p)) (g : RealSpace p → RealSpace n), AnalyticSystem A G g F D →
        n ≤ u F ∧ Cost (T.atom n) (p+n)
          {z | project (left p n) z ∈ G ∧ project (right p n) z = g (project (left p n) z)}
          (u F) ((D+2)^u F) ∧
          ∀ b a (s : Fin a → Fin (p+b) ⊕ Fin n) (B : Set (RealSpace a)),
            p+b ≤ F → Cost A a B F D → Cost (T.atom n) (p+b)
              {z | project (left p b) z ∈ G ∧ Chain.read s z (g (project (left p b) z)) ∈ B}
              (u F) ((D+2)^u F)) ∧
      ∀ M : Assignment, (∀ n X F D, M n X F D → AnalyticGraphs A n X F D) →
        Conversion T (adjoin A M) u ∧ Effective (adjoin A M)

theorem branches_verified : BranchClaims := by
  intro L A H h hp
  obtain ⟨C,hc⟩ := scalar_step
  obtain ⟨T⟩ := exists_system (C := C) hc h hp
  refine ⟨T,outputRate T,outputRate_primrec T,outputRate_mono T,?_,?_⟩
  · intro p n F D G g hg
    have := outputRate_large T F
    have := hg.arity
    exact ⟨by omega,hg.joint_cost T,fun _ _ s B he hb => hg.output_cost T s B he hb⟩
  · intro M hm
    have ht := analytic_conversion T hm
    exact ⟨ht,ht.effective (outputRate_primrec T) (outputRate_mono T)⟩

def Claims : Prop :=
  Effective PolynomialGraphs ∧ (∃ C : StageRate, Universal C) ∧ BranchClaims ∧ FamilyClaims

theorem geometry_verified : Claims := ⟨polynomial_extension,scalar_step,branches_verified,families_verified⟩

end
end SharpLN.Triangular
