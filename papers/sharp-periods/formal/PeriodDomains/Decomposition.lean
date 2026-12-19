module

public import PeriodDomains.Elimination
public import PeriodDomains.Shapes
public import PeriodDomains.Contraction

@[expose] public section

/-!
# Cylindrical algebraic decomposition for simultaneous real formulas

The cells at each level use one common list of sign tests. They
are contractible and have regular polynomial presentations locally.
The whole decomposition, including all its levels, fits the
numerical bound of §5.1.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Delineation
open SharpLN.SmoothSA (Pol)

namespace SharpPeriods.Boxes

variable {k N D m : ℕ}

private theorem equal_or_disjoint (s : Finset (Pol k)) (x y : RealSpace k) :
    region s x = region s y ∨ Disjoint (region s x) (region s y) := by
  by_cases h : y ∈ region s x
  · exact Or.inl (reg_eq h)
  · exact Or.inr (Set.disjoint_left.mpr fun _ hx hy => h (reg_trans hx (reg_symm hy)))

/-- Use the realized sign profiles themselves as the cells of
an ordinary sharp cylindrical decomposition. -/
theorem SignTower.decompose (T : SignTower N) (hk : k ≤ N) (X : Fin m → Set (RealSpace k))
    (h : ∀ i, Invariant (T.tests k) (X i)) :
    ∃ P : Decomposition X (range (region (T.tests k))).ncard,
      ∀ i, ∃ x, P.part i = region (T.tests k) x := by
  classical
  let t := T.tests k
  let I := range (region t)
  let _ : Fintype I := (regions_finite t).fintype
  have he : Fintype.card I = I.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e := (Fintype.equivFin I).trans (finCongr he)
  choose x hx using fun i : Fin I.ncard => (e.symm i).prop
  let S (i : Fin I.ncard) := region t (x i)
  have hc (i) : IsCell (S i) := region_isCell (T.cylindrical k hk) _
  have hcover (y : RealSpace k) : ∃ i, y ∈ S i := by
    let j : I := ⟨region t y, mem_range_self y⟩
    refine ⟨e j, ?_⟩
    rw [show S (e j) = (e.symm (e j)).val from hx _, e.symm_apply_apply]
    exact reg_refl t y
  have hsep (i j : Fin I.ncard) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    rcases equal_or_disjoint t (x i) (x j) with he | hd
    · rw [hx, hx] at he
      exact (hij (e.symm.injective (Subtype.ext he))).elim
    · exact hd
  have hproj (r) (hr : r ≤ k) (i j : Fin I.ncard) :
      Formula.front hr '' S i = Formula.front hr '' S j ∨
        Disjoint (Formula.front hr '' S i) (Formula.front hr '' S j) := by
    change Formula.front hr '' region (T.tests k) (x i) = _ ∨ _
    simp only [S, t, T.image hr hk]
    exact equal_or_disjoint _ _ _
  have hcompat (i : Fin I.ncard) (j : Fin m) : S i ⊆ X j ∨ Disjoint (S i) (X j) := by
    by_cases hh : x i ∈ X j
    · exact Or.inl fun y hy => (h j _ _ hy).mp hh
    · exact Or.inr (Set.disjoint_left.mpr fun y hy hz => hh ((h j _ _ hy).mpr hz))
  exact ⟨⟨S, hc, fun i => (hc i).connected, hcover, hsep, hproj, hcompat⟩, fun i => ⟨x i, rfl⟩⟩

/-- The numerical bound charges all levels, independently of the
number of Boolean operations, quantifier alternations or formulas.
Every cell is cut out locally by equations of full row rank. -/
theorem quantified_decomposition (s : Finset (Pol N)) (hs : ListBound s D) :
    ∃ T : SignTower N, s ⊆ T.tests N ∧ T.total ≤ (D + 2)^cadExponent N ∧
      ∀ k ≤ N, ∀ (m : ℕ) (f : Fin m → SignFormula N k), (∀ j, (f j).tests ⊆ s) →
        ∃ c ≤ (D + 2)^cadExponent N, ∃ P : Decomposition (fun j => (f j).realize) c,
          c * testBudget (T.tests k) ≤ (D + 2)^cadExponent N ∧
          ∀ i, ContractibleSpace (P.part i) ∧ ∃ x, P.part i = region (T.tests k) x ∧
            RegularEquations (T.tests k) x := by
  obtain ⟨T, ht, hb, hi⟩ := common_elimination s hs
  refine ⟨T, ht, by omega, fun k hk m f hf => ?_⟩
  obtain ⟨P, hP⟩ := T.decompose hk (fun j => (f j).realize) (fun j => (hi k hk).2 _ (hf j))
  have hlevel : levelCost (T.tests k) ≤ T.total :=
    Finset.single_le_sum (f := fun k => levelCost (T.tests k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have hl : levelCost (T.tests k) ≤ (D + 2)^cadExponent N := by omega
  refine ⟨_, (count_le_cost _).trans hl, P, hl, fun i => ⟨cell_contractible (P.cell i), ?_⟩⟩
  obtain ⟨x, hx⟩ := hP i
  exact ⟨x, hx, (T.cylindrical k hk).regular x⟩

end SharpPeriods.Boxes
