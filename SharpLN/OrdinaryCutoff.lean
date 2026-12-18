module

public import SharpLN.OrdinaryCover
public import SharpLN.OrdinaryNoetherian

@[expose] public section

/-!
# Cost of the support from a finite trajectory test

This gives a second route to the compact support. Any uniform
bound on the cutoff suffices. Without such an estimate we
still obtain a semialgebraic support for every fixed system.
-/

namespace SharpLN.Ordinary

open MvPolynomial Set FiberDescent

noncomputable section

set_option autoImplicit false

def JetBound (U : ℕ → ℕ) : Prop :=
  ∀ (σ ι : Type) [Fintype σ] (D : ℕ) (V : PolyField σ) (p : ι → MvPolynomial σ ℝ),
    Fintype.card σ ≤ D → (∀ i, (V i).totalDegree ≤ D) → (∀ i, (p i).totalDegree ≤ D) →
      Cutoff V p (U D)

def cutoffDegree (B n : ℕ) := 4*B+2 + (12*(B+1)^2*(n+1) + (2*B+1 + n*(B+1)))

theorem cutoffDegree_primrec : Primrec₂ cutoffDegree := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hu : Primrec (fun z : ℕ × ℕ => z.1 + 1) := Primrec.succ.comp .fst
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .fst) (.const _))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) (hp.comp hu (.const _))) (Primrec.succ.comp .snd))
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const _) .fst))
        (Primrec.nat_mul.comp .snd hu)))).to₂

namespace LocalGraph

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

theorem supported_of_cutoff {n : ℕ}
    (h : Cutoff (H.speed (boxSize B T)) (H.commutator T) n) :
    ∃ K, H.Supported T K (cutoffDegree B n) := by
  let V := H.speed (boxSize B T)
  let P (u : (I × Extended I J) × Fin (n+1)) := PathPolynomial.test V (H.commutator T u.1) u.2.val
  let Z := {z | ∀ u, MvPolynomial.eval z (P u) = 0}
  let K := box a B T ∩ travel a (boxSize B T) ⁻¹' Z
  have he (z : I ⊕ J → ℝ) : travel a (boxSize B T) z ∈ Z ↔ H.Flat T z := by
    constructor
    · intro hz i j
      exact h _ (fun u k hk => hz (u, ⟨k, by omega⟩)) (i,j)
    · intro hz u
      exact hz u.1.1 u.1.2 u.2.val
  have hc : IsClosed Z := by
    unfold Z
    rw [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_eq (continuous_iff_continuousAt.mpr
      fun z => (polynomial_deriv (P u) z).continuousAt) continuous_const
  have hd (u) : (P u).totalDegree ≤ 2*B+1 + n*(B+1) :=
    (PathPolynomial.test_degree _ _ (H.speed_degree _) _ _).trans (Nat.add_le_add
      (H.commutator_degree T _) (Nat.mul_le_mul_right _ (by have := u.2.isLt; omega)))
  have hs : SignBudget id Z (12*(B+1)^2*(n+1) + (2*B+1+n*(B+1))) := by
    refine budget_mono (budget_zero P hd) ?_
    simp only [Extended, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    refine Nat.add_le_add_right (Nat.mul_le_mul_right (n+1) ?_) _
    have := H.dim_base
    have := H.dim_fiber
    calc
      _ ≤ (2*B) * (6*B) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by nlinarith
  refine ⟨K, (compact_box T).inter_right (hc.preimage (travel_smooth a _).continuous),
    budget_inter (H.box_budget T) (travel_budget _ hs), inter_subset_left, fun z hz => (he z).mp hz.2, ?_⟩
  intro x hx
  exact ⟨H.emb_box T (Metric.ball_subset_closedBall hx), (he _).mpr
    (H.emb_flat T (Metric.ball_subset_ball (boxSize_le H.size T) hx))⟩

theorem exists_supported : ∃ D K, H.Supported T K D := by
  obtain ⟨n,hn⟩ := exists_cutoff (H.speed (boxSize B T)) (H.commutator T)
  exact ⟨_,H.supported_of_cutoff T hn⟩

theorem supported_of_jets {U : ℕ → ℕ} (hU : JetBound U) :
    ∃ K, H.Supported T K (cutoffDegree B (U (6*B+1))) := by
  refine H.supported_of_cutoff T (hU _ _ (6*B+1) _ _ ?_
    (fun i => (H.speed_degree _ i).trans (by omega)) (fun u => (H.commutator_degree T u).trans (by omega)))
  have := H.dim_base
  have := H.dim_fiber
  simp only [Extended, Fintype.card_sum]
  omega

end LocalGraph

end
end SharpLN.Ordinary
