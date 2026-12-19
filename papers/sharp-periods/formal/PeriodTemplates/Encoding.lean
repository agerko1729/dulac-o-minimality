module

public import PeriodWitness.Theorem
public import PeriodDomains.Syntax
public import PeriodCycles.Quantify

@[expose] public section

/-!
# Encoding integral templates with a separate coefficient map
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Templates

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Volumes Counts Set SharpLN.Delineation

variable {N n a m : ℕ}

/-- Bounds allow more tests and temporary coordinates than the tree
convention needs. Real constants are unrestricted. -/
def Code (N : ℕ) (X : Set (RealSpace n)) : Prop :=
  ∃ l ≤ upper 1 N, n ≤ l ∧ ∃ q : SignFormula l n, ListBound q.tests (upper 1 N) ∧ q.realize = X

theorem treeDegree (N : ℕ) : (N+2)^N ≤ upper 1 N :=
  power_le_levelZero (by omega) (by omega)

theorem treeArity (ha : a ≤ N) (hm : m ≤ N) : a+(m+1) ≤ upper 1 N := by
  have h : (2^20+N+1)^4+1 ≤ upper 1 N := levelZero_lower _
  ring_nf at h
  omega

theorem of_tests {X : Set (RealSpace n)} {d : ℕ} (hn : n ≤ upper 1 N)
    (h : FiberDescent.SignBudget id X d) (hd : d ≤ upper 1 N) : Code N X := by
  obtain ⟨s,hc,hg,hi⟩ := h
  obtain ⟨q,hq,hsub,_⟩ := (show Invariant s X from hi).formula
  exact ⟨n,hn,le_rfl,q,⟨(Finset.card_le_card hsub).trans (hc.trans hd),
    fun p hp => (hg p (hsub hp)).trans hd⟩,hq⟩

theorem of_tree {X : Set (RealSpace n)} (hn : n ≤ upper 1 N) (h : TemplateBound X N) : Code N X :=
  of_tests hn h.signBudget (treeDegree N)

theorem shifted (k N : ℕ) : upper k (upper 1 N) ≤ upper (k+2) N := by
  have h : Height.Within (2^20+N) 2 (2^20+upper 1 N) :=
    (show Height.Within (2^20+N) 0 (2^20) from Nat.le_add_right ..).add
      (show Height.Within (2^20+N) 1 (upper 1 N) from le_rfl)
  exact Counts.combine h (show Height.Within (2^20+upper 1 N) k (upper k (upper 1 N)) from le_rfl)

attribute [local irreducible] upper

theorem Code.integral {A : RealSpace a → Set (RealSpace m)} {w : RealSpace a → RealSpace m → ℝ}
    (h : Code N (familyGraph A w)) :
    Psi (a+1) (Volumes.graph (convergence A w) (Volumes.value A w)) (upper 254 N) (upper 254 N) ∧
      Psi a (convergence A w) (upper 254 N) (upper 254 N) := by
  obtain ⟨l,hl,hn,q,hq,he⟩ := h
  obtain ⟨h₁,h₂⟩ := Witness.integrals_verified _ _ _ _ _ hl le_rfl hn q A w hq he
  have hb := shifted 252 N
  exact ⟨h₁.enlarge hb hb,h₂.enlarge hb hb⟩

end SharpPeriods.Templates
