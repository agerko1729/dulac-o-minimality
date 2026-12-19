module

public import PeriodIntrinsic.Scalar
public import PeriodConverse.Branches

@[expose] public section

/-!
# Definability of a transported linear combination
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set SharpLN.Filtration Converse

variable {a b m N q : ℕ} {U : Set (RealSpace a)} {L : Assignment} {f : RealSpace a → ℝ}

theorem Scalar.definable (h : Scalar U f N) (hL : Converse.Integrals L) : Extends L U f := by
  obtain ⟨n,S,w,_,hs,hv⟩ := h
  exact ⟨_,_,fun _ ht => (hv _ ht).1,fun _ ht => (hv _ ht).2,(hL _ _ _ _ _ hs).1⟩

variable {g : Fin q → RealSpace a → ℂ}

def Scalars (U : Set (RealSpace a)) (g : Fin q → RealSpace a → ℂ) (N : ℕ) : Prop :=
  q ≤ N ∧ ∀ i s, Scalar U (fun t => coord s (g i t)) N

theorem Scalars.definable (h : Scalars U g N) (hL : Converse.Integrals L) (w : Fin q → ℂ)
    (out : Fin m → ℂ →L[ℝ] ℝ) : Patch L U (fun t i => out i (∑ j, w j*g j t)) :=
  Extends.vector fun i => Extends.components (fun j s => (h.2 j s).definable hL) w (out i)

theorem Scalars.price (h : Scalars U g N) (hm : m ≤ 2) (hb : b+a+2 ≤ N)
    {P : ℕ → ℕ} (hP : Volumes.IntegralBound P) (w : Fin q → ℂ) (out : Fin m → ℂ →L[ℝ] ℝ) :
    GraphOn U (fun t i => out i (∑ j, w j*g j t)) (chainCost P N - b) (chainCost P N) := by
  have ht := h.1
  have hg := combination_cost g (fun i s => (h.2 i s).graph hP) w out
  rw [Fintype.card_fin] at hg
  refine hg.enlarge ?_ ?_
  · apply Nat.le_sub_of_add_le
    unfold chainCost
    nlinarith
  · have hh := Nat.mul_le_mul_right (simplexCost P N+2) (by omega : q*2 ≤ 2*N)
    unfold chainCost
    nlinarith

end SharpPeriods.Intrinsic
