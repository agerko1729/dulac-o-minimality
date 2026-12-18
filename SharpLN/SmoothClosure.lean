module

public import SharpLN.SmoothElimination
import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# A primitive-recursive budget for closure

The tube condition uses one positive radius and a witness
for proximity in the sup norm. Eliminate the witness, then
eliminate a radius at which proximity fails.
-/

namespace SharpLN.SmoothSA

open Set Function MvPolynomial FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {m D : ℕ}

private def radius (m : ℕ) : Set (Space (m+1)) := {z | 0 < z (Fin.last m)}

private theorem radius_cost : SignBudget id (radius m) 2 := by
  let p : Unit → Pol (m+1) := fun _ => X (Fin.last m)
  have h := budget_tests (X := radius m) (c := id) p (D := 1) (by simp [p])
    (fun x y h => by simpa [p, radius] using (h ()).1)
  simpa using h

private def tube (S : Set (Space m)) : Set (Space (m+1+m)) :=
  {z | tail (m+1) m z ∈ S ∧ ∀ i : Fin m,
    |head (m+1) m z i.castSucc - tail (m+1) m z i| < head (m+1) m z (Fin.last m)}

private theorem tube_cost {S : Set (Space m)} (hS : SignBudget id S D) :
    SignBudget id (tube S) (D + 2*m + 3) := by
  have h : SignBudget id (tail (m+1) m ⁻¹' S) D :=
    budget_affine hS (fun i => X (i.natAdd (m+1))) (by simp) fun _ _ => eval_X _
  let r : Pol (m+1+m) := X ((Fin.last m).castAdd m)
  let v (i : Fin m) : Pol (m+1+m) := X (i.castSucc.castAdd m) - X (i.natAdd (m+1))
  let T := {z | ∀ i : Fin m, |head (m+1) m z i.castSucc - tail (m+1) m z i| < head (m+1) m z (Fin.last m)}
  let p : Fin m ⊕ Fin m → Pol (m+1+m) := Sum.elim (fun i => r-v i) (fun i => r+v i)
  have hv (i) : (v i).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simp)
  have hr : r.totalDegree ≤ 1 := by simp [r]
  have hp (i) : (p i).totalDegree ≤ 1 := by
    cases i
    · exact (totalDegree_sub _ _).trans (max_le hr (hv _))
    · exact (totalDegree_add _ _).trans (max_le hr (hv _))
  have ht (z) : z ∈ T ↔ ∀ i, 0 < MvPolynomial.eval z (p i) := by
    simp only [T, mem_ofPred_eq, head, tail, Function.comp_apply, abs_lt, Sum.forall,
      p, Sum.elim_inl, Sum.elim_inr, eval_sub, eval_add, r, v, eval_X]
    constructor
    · exact fun h => ⟨fun i => by linarith [(h i).2],fun i => by linarith [(h i).1]⟩
    · exact fun h i => ⟨by linarith [h.2 i],by linarith [h.1 i]⟩
  have h' := budget_tests (c := id) (X := T) p hp (fun z w hz =>
    (ht z).trans ((forall_congr' fun i => (hz i).1).trans (ht w).symm))
  refine budget_mono (budget_inter h h') ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem tube_proj (S : Set (Space m)) (x : Space m) {t : ℝ} (ht : 0 < t) :
    Fin.snoc x t ∈ head (m+1) m '' tube S ↔ ∃ y ∈ S, dist x y < t := by
  constructor
  · rintro ⟨z,⟨hz,hy⟩,he⟩
    refine ⟨_,hz,(dist_pi_lt_iff ht).mpr fun i => ?_⟩
    simpa [he, Real.dist_eq] using hy i
  · rintro ⟨y,hy,hd⟩
    refine ⟨Fin.append (Fin.snoc x t) y,?_,head_append _ _ _⟩
    simp only [tube, mem_ofPred_eq, tail_append, head_append, Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨hy,fun i => by simpa [Real.dist_eq] using (dist_pi_lt_iff ht).mp hd i⟩

private theorem closure_eq (S : Set (Space m)) :
    closure S = (project (radius m ∩ (head (m+1) m '' tube S)ᶜ))ᶜ := by
  ext x
  simp only [Metric.mem_closure_iff, project, mem_compl_iff, mem_ofPred_eq, mem_inter_iff,
    radius, Fin.snoc_last, not_exists, not_and, not_not]
  exact forall_congr' fun ε => imp_congr_right fun hε => (tube_proj S x hε).symm

def closeCost (e : ℕ → ℕ → ℕ) (m D : ℕ) := advance e (2 + (advance e)^[m] (D+2*m+3))

theorem closeCost_primrec {e : ℕ → ℕ → ℕ} (he : Primrec₂ e) : Primrec₂ (closeCost e) := by
  have h : Primrec (fun z : ℕ × ℕ => z.2 + 2*z.1+3) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp .snd (Primrec.nat_mul.comp (.const _) .fst)) (.const _)
  have ha := advance_primrec he
  exact (ha.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_iterate .fst h (ha.comp₂ .right)))).to₂

theorem Eliminate.closure {e : ℕ → ℕ → ℕ} (he : Eliminate e) {S : Set (Space m)}
    (hS : SignBudget id S D) : SignBudget id (closure S) (closeCost e m D) := by
  rw [closure_eq]
  have h₁ := he.block m (tube_cost hS) (by omega)
  have h₂ := budget_inter radius_cost (complement_budget h₁)
  have := advance_le e m (D+2*m+3)
  exact complement_budget (he.advance h₂ (by omega))

end
end SharpLN.SmoothSA
