module

public import SharpLN.OrdinarySupport
public import SharpLN.OrdinarySigns

@[expose] public section

/-!
# Cost of a compact support in the ordinary box

The only geometric input here concerns real algebraic equations
and a single polynomial field. The rest of the construction
preserves primitive-recursive budgets.
-/

namespace SharpLN.Ordinary

open MvPolynomial Set FiberDescent

open scoped BigOperators

noncomputable section

set_option autoImplicit false

/-- Tangency partitions with a sign budget on the closure of the tangent pieces. -/
def TangencyBound (U : ℕ → ℕ) : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (D : ℕ) (V : PolyField σ) (p : ι → MvPolynomial σ ℝ),
    Fintype.card σ ≤ D → Fintype.card ι ≤ D → (∀ i, (V i).totalDegree ≤ D) →
    (∀ i, (p i).totalDegree ≤ D) →
    ∃ C : TangentCover V {x | ∀ i, eval x (p i) = 0}, SignBudget id C.support (U D)

def tangentDegree (B : ℕ) := 12 * (B+1)^2

def supportDegree (U : ℕ → ℕ) (B : ℕ) := 4*B+2 + U (tangentDegree B)

theorem supportDegree_primrec {U : ℕ → ℕ} (h : Primrec U) : Primrec (supportDegree U) := by
  have hp : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _))
    (h.comp (Primrec.nat_mul.comp (.const _) (hp.comp .succ (.const _))))

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

namespace LocalGraph

include H in
theorem box_budget : SignBudget id (box (J := J) a B T) (4*B+2) := by
  let l : I ⊕ J → Pol I J := Sum.elim (fun i => C (a i) - X (.inl i)) (fun k => X (.inr k))
  let r : I ⊕ J → ℝ := Sum.elim (fun _ => boxSize B T) (fun _ => B)
  let p (i : I ⊕ J) := (l i)^2 - C ((r i)^2)
  have hr (i) : 0 ≤ r i := by
    cases i
    · exact (boxSize_pos H.size T).le
    · exact Nat.cast_nonneg _
  have hl (i) : (l i).totalDegree ≤ 1 := by
    cases i
    · exact (totalDegree_sub _ _).trans (by simp)
    · simp [l]
  have hd (i) : (p i).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ _).trans
      (show 2 * (l i).totalDegree ≤ 2 by have := hl i; omega)) (by simp only [totalDegree_C, Nat.zero_le]))
  have he (z : I ⊕ J → ℝ) : z ∈ box a B T ↔ ∀ i, ¬ 0 < MvPolynomial.eval z (p i) := by
    have h (i : I ⊕ J) : ¬ 0 < MvPolynomial.eval z (p i) ↔ |MvPolynomial.eval z (l i)| ≤ r i := by
      unfold p
      rw [not_lt, eval_sub, eval_pow, eval_C, sub_nonpos, ← sq_abs]
      exact sq_le_sq₀ (abs_nonneg _) (hr i)
    simp_rw [h]
    simp [box, l, r, Sum.forall]
  refine budget_mono (budget_tests p hd (fun z w h => (he z).trans
    ((forall_congr' fun i => not_congr (h i).1).trans (he w).symm))) ?_
  have := H.dim_base
  have := H.dim_fiber
  rw [Fintype.card_sum]
  omega

omit [DecidableEq I] [Fintype I] [Fintype J] in
theorem travel_budget (s : ℝ) {Z : Set (Extended I J → ℝ)} {D : ℕ} (h : SignBudget id Z D) :
    SignBudget id (travel a s ⁻¹' Z) D := by
  let p : Extended I J → Pol I J := Sum.elim X (fun i => (C (a i) - X (.inl i)) * C s⁻¹)
  refine budget_affine h (f := travel a s) (b := id) p ?_ ?_
  · rintro (i | i)
    · simp [p]
    · simp only [p, Sum.elim_inr]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, add_zero]
      exact (totalDegree_sub _ _).trans (by simp)
  · intro z i
    cases i <;> simp [p, div_eq_mul_inv]

/-- The support is independent of the degree of the test polynomials. -/
def Supported (K : Set (I ⊕ J → ℝ)) (D : ℕ) : Prop :=
  IsCompact K ∧ SignBudget id K D ∧ K ⊆ box a B T ∧ (∀ z ∈ K, H.Flat T z) ∧
    MapsTo H.emb (Metric.ball a (boxSize B T)) K

theorem supported_of_tangency {U : ℕ → ℕ} (hU : TangencyBound U) :
    ∃ K, H.Supported T K (supportDegree U B) := by
  have hN : Fintype.card (Extended I J) ≤ 6*B := by
    have := H.dim_base
    have := H.dim_fiber
    simp only [Extended, Fintype.card_sum]
    omega
  have hi : Fintype.card (I × Extended I J) ≤ tangentDegree B := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul H.dim_base hN).trans (by unfold tangentDegree; nlinarith)
  have hN' : 6*B+1 ≤ tangentDegree B := by unfold tangentDegree; nlinarith
  obtain ⟨C,hC⟩ := hU _ _ (tangentDegree B) (H.speed (boxSize B T)) (H.commutator T)
    (by omega) hi (fun i => (H.speed_degree _ i).trans (by omega))
    (fun i => (H.commutator_degree T i).trans (by omega))
  exact ⟨H.speedSupport T C,H.compact_support T C,budget_inter (H.box_budget T) (travel_budget _ hC),
    inter_subset_left, fun _ hz => H.support_flat T C hz, fun {_} hx => H.emb_support T C hx⟩

end LocalGraph

end
end SharpLN.Ordinary
