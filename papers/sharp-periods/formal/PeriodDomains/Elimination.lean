module

public import PeriodDomains.Formulas

@[expose] public section

/-!
# An explicit quantifier-free sign description

Write each retained region as a conjunction of its realized signs,
and take their disjunction. The cost counts repeated tests even
between different terms of this disjunction.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region)
open SharpLN.Formula (Comparison signLiteral)

namespace SharpPeriods.Boxes

variable {k n N D : ℕ}

/-- Each occurrence of a polynomial test costs one plus its degree. -/
def SignFormula.written : {n : ℕ} → SignFormula N n → ℕ
  | _, .truth => 0
  | _, .atom _ _ p => 1 + p.totalDegree
  | _, .neg f => f.written
  | _, .conj f g => f.written + g.written
  | _, .disj f g => f.written + g.written
  | _, .ex _ f => f.written
  | _, .all _ f => f.written

private theorem region_formula (s : Finset (Pol k)) (x : RealSpace k) :
    ∃ f : SignFormula k k, f.realize = region s x ∧ f.tests ⊆ s ∧
      f.written = ∑ p ∈ s, (1 + p.totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.truth, ?_, Finset.Subset.refl _, rfl⟩
    ext y
    simp [SignFormula.realize, region, SmoothSA.SameSigns]
  | @insert p s hp ih =>
    obtain ⟨g, hg, hsub, hcost⟩ := ih
    let op : Comparison :=
      if 0 < eval x p then .positive else if eval x p = 0 then .zero else .negative
    refine ⟨.conj (.atom le_rfl op p) g, ?_, ?_, ?_⟩
    · simp only [SignFormula.realize, hg]
      ext y
      simp only [mem_inter_iff, region, SmoothSA.SameSigns, mem_ofPred_eq, Finset.forall_mem_insert]
      refine and_congr_left fun _ => ?_
      unfold op
      split <;> try split
      all_goals simp only [signLiteral, zeros, mem_ofPred_eq]
      all_goals grind
    · change {rename id p} ∪ g.tests ⊆ insert p s
      rw [rename_id_apply]
      exact Finset.union_subset (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (hsub.trans (Finset.subset_insert p s))
    · rw [SignFormula.written, SignFormula.written, Finset.sum_insert hp, hcost]

private theorem disjunction {ι : Type*} (u : Finset ι) (s : Finset (Pol k))
    (X : ι → Set (RealSpace k))
    (h : ∀ i ∈ u, ∃ f : SignFormula k k, f.realize = X i ∧ f.tests ⊆ s ∧ f.written ≤ D) :
    ∃ f : SignFormula k k, f.realize = ⋃ i ∈ u, X i ∧ f.tests ⊆ s ∧ f.written ≤ u.card * D := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨.neg .truth, by simp [SignFormula.realize, SignFormula.tests, SignFormula.written]⟩
  | @insert i u hi ih =>
    obtain ⟨f, hf, hfs, hfd⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨g, hg, hgs, hgd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨.disj f g, ?_, Finset.union_subset hfs hgs, ?_⟩
    · rw [SignFormula.realize, hf, hg, Finset.set_biUnion_insert]
    · rw [SignFormula.written, Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega

theorem count_le_cost (s : Finset (Pol k)) : (range (region s)).ncard ≤ levelCost s :=
  Nat.le_mul_of_pos_right _ (testBudget_pos s)

/-- No quantifier can be formed at level k with only k available
coordinates. These formulas hence use Boolean operations and signs only. -/
theorem Invariant.formula {s : Finset (Pol k)} {X : Set (RealSpace k)} (h : Invariant s X) :
    ∃ f : SignFormula k k, f.realize = X ∧ f.tests ⊆ s ∧ 1 + f.written ≤ 2 * levelCost s := by
  classical
  let I := (regions_finite s).toFinset
  let J := I.filter (· ⊆ X)
  have hmem (c : Set (RealSpace k)) : c ∈ J ↔ c ∈ range (region s) ∧ c ⊆ X := by
    simp [I, J]
  have he : ⋃ c ∈ J, c = X := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c, hc, hx⟩
      exact ((hmem c).mp hc).2 hx
    · intro hx
      refine ⟨region s x, (hmem _).mpr ⟨mem_range_self _, ?_⟩, Delineation.reg_refl _ _⟩
      exact fun y hy => (h x y hy).mp hx
  obtain ⟨f, hf, hsub, hd⟩ := disjunction (D := testBudget s) J s (fun c => c) (by
    intro c hc
    obtain ⟨x, rfl⟩ := ((hmem c).mp hc).1
    obtain ⟨g, hg, hs, hw⟩ := region_formula s x
    exact ⟨g, hg, hs, by unfold testBudget; omega⟩)
  have hle : J.card ≤ (range (region s)).ncard := by
    rw [ncard_eq_toFinset_card _ (regions_finite s)]
    exact Finset.card_filter_le _ _
  have hp : 0 < (range (region s)).ncard :=
    (ncard_pos (regions_finite s)).mpr ⟨_, mem_range_self 0⟩
  have hl : 0 < levelCost s := hp.trans_le (count_le_cost s)
  have hw : f.written ≤ levelCost s := hd.trans (Nat.mul_le_mul_right _ hle)
  exact ⟨f, hf.trans he, hsub, by omega⟩

/-- Quantitative real quantifier elimination with the exponent of §5.1. -/
theorem quantifier_elimination (f : SignFormula N k) (hk : k ≤ N) (hs : ListBound f.tests D) :
    ∃ g : SignFormula k k, g.realize = f.realize ∧ 1 + g.written ≤ (D + 2)^cadExponent N := by
  obtain ⟨T, ht, hb⟩ := SignTower.build f.tests hs
  obtain ⟨g, hg, _, hd⟩ := (T.invariant f ht).formula
  refine ⟨g, hg, hd.trans ?_⟩
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (levelCost_le hk (hb k hk))

end SharpPeriods.Boxes
