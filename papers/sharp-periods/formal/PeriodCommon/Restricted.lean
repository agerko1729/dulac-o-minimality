module

public import PeriodConverse.Reduct
public import PeriodTemplates.Language

@[expose] public section

/-!
# A common change of degree scale on a specified reduct
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Common

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpPeriods.Boxes SharpPeriods.Converse Set

variable {L M B : Assignment} {G : ℕ → ℕ}

def InBox (L : Assignment) :=
  ∀ n X F D, L n X F D → ∃ f d, Psi n X f d

/-- Retain the sets of the specified language, with every
positive degree allowed by the analytic expression estimate. -/
def Restricted (L : Assignment) : Assignment := fun n X F D =>
  Def L X ∧ 1 ≤ D ∧ ∃ A ≤ F, ∃ k ≤ F, Psi n X A ((A+3)*(D+A+2)^cadExponent k)

theorem bounded (L : Assignment) : Templates.Bounded (Restricted L) := fun _ _ _ _ h => h.2

theorem included (L : Assignment) : Included (Restricted L) L := of_atoms fun _ _ _ _ h => h.1

theorem restricted_of_psi {n f d : ℕ} {X : Set (RealSpace n)} (h : Def L X)
    (hp : Psi n X f d) (hd : 0 < d) : Restricted L n X f d := by
  refine ⟨h,hd,f,le_rfl,0,Nat.zero_le _,hp.enlarge le_rfl ?_⟩
  have hk : 0 < cadExponent 0 := by unfold cadExponent; positivity
  have he : d+f+2 ≤ (d+f+2)^cadExponent 0 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < d+f+2) hk
  exact (by omega : d ≤ d+f+2) |>.trans (he.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem InBox.included (h : InBox L) : Included L (Restricted L) := by
  apply of_atoms
  intro n X F D he
  obtain ⟨f,d,hψ⟩ := h _ _ _ _ he
  have hL := Language.definable_of_cost (Cost.atom he)
  exact Language.definable_of_cost (Cost.atom
    (restricted_of_psi hL (hψ.enlarge le_rfl (Nat.le_succ d)) (Nat.succ_pos _)))

theorem in_box {L : Assignment} (h : Templates.Bounded L) : InBox L := by
  intro n X F D he
  obtain ⟨_,A,_,k,_,hp⟩ := h _ _ _ _ he
  exact ⟨A,_,hp⟩

/-- The sharp axioms and effective cell decomposition hold on the
original first-order definable sets. No prices of L are assumed. -/
structure Sharp (L B : Assignment) (G : ℕ → ℕ) : Prop where
  structureTheorem : Reduct.Sharp (Restricted L) B G
  exhaustive : ∀ n (X : Set (RealSpace n)), (∃ F D, B n X F D) ↔ Def L X

theorem InBox.sharp (h : InBox L) : ∃ B G, Sharp L B G := by
  obtain ⟨_,B,G,hs⟩ := (bounded L).sharp
  refine ⟨B,G,hs,fun n X => (hs.exhaustive n X).trans ?_⟩
  exact ⟨Common.included L n X,h.included n X⟩

theorem supported (h : Templates.Bounded M) (hg : Included M L) :
    ∀ n X F D, M n X F D → Restricted L n X F D :=
  fun _ _ _ _ he => ⟨hg.atom he,h _ _ _ _ he⟩

theorem Sharp.keep (h : Sharp L B G) (hm : Templates.Bounded M) (hg : Included M L) :
    ∀ n X F D, M n X F D → B n X F D :=
  fun _ _ _ _ he => h.structureTheorem.keep _ _ _ _ (.atom (supported hm hg _ _ _ _ he))

end SharpPeriods.Common
