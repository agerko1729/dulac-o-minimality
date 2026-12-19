module

public import PeriodDomains.Decomposition

@[expose] public section

/-!
# Presentation costs with quantified branch restrictions

Use one tower for the parameter, slot and quantified variables.
Only the tests at the parameter-and-slot level enter the expression
for the resulting graph.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region Cylindrical)
open SharpLN.Formula (back rightIndex)

namespace SharpPeriods.Boxes

variable {a b m n k A D N : ℕ} {ι : Type*}

/-- Two points make the same decisions for the available tests. -/
def SameTruth (s : Finset (Pol N)) (x y : RealSpace k) : Prop :=
  ∀ f : SignFormula N k, f.tests ⊆ s → (x ∈ f.realize ↔ y ∈ f.realize)

/-- The coefficient relation and all cuts on which a branch can be
chosen anew are determined by formulas on the common test list. -/
def CutDomain (s : Finset (Pol N)) (U : Set (RealSpace k)) (l : RealSpace k → ι) : Prop :=
  ∀ x y, SameTruth s x y → (x ∈ U ↔ y ∈ U) ∧ (x ∈ U → l y = l x)

theorem CutDomain.of_formulas {s : Finset (Pol N)} (u : SignFormula N k) (hu : u.tests ⊆ s)
    (f : ι → SignFormula N k) (hf : ∀ i, (f i).tests ⊆ s) :
    CutDomain s u.realize (fun x => {i | x ∈ (f i).realize}) :=
  fun _ _ h => ⟨h u hu, fun _ => Set.ext fun i => (h _ (hf i)).symm⟩

theorem SameTruth.signs {s : Finset (Pol k)} {x y : RealSpace k} (h : SameTruth s x y) :
    y ∈ region s x := by
  intro p hp
  have he (op : Formula.Comparison) : (SignFormula.atom le_rfl op p).tests ⊆ s := by
    change {rename id p} ⊆ s
    simpa only [rename_id_apply, Finset.singleton_subset_iff]
  exact ⟨h (.atom le_rfl .positive p) (he _), h (.atom le_rfl .zero p) (he _)⟩

theorem CutDomain.of_signs {s : Finset (Pol k)} {U : Set (RealSpace k)} {l : RealSpace k → ι}
    (hs : Invariant s U) (hl : ∀ x ∈ U, ∀ y ∈ region s x, l y = l x) :
    CutDomain s U l :=
  fun x y h => ⟨hs x y h.signs, fun hx => hl x hx y h.signs⟩

/-- Tests for the slot cells are lifted past the parameters. The
remaining quantified coordinates are unused. -/
private def slotTests (h : b + a ≤ N) (s : Finset (Pol a)) : Finset (Pol N) :=
  s.image (fun p => rename (Fin.castLE h) (rename (rightIndex (Nat.le_add_left a b)) p))

private theorem budget_slots (h : b + a ≤ N) {s : Finset (Pol N)} {p : Finset (Pol a)}
    (hs : ListBound s D) (hp : ListBound p A) : ListBound (s ∪ slotTests h p) (D + A) := by
  constructor
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs.card (Finset.card_image_le.trans hp.card))
  · intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact (hs.degree _ hq).trans (by omega)
    obtain ⟨p, hpm, rfl⟩ := Finset.mem_image.mp hq
    exact (totalDegree_rename_le _ _).trans ((totalDegree_rename_le _ _).trans
      ((hp.degree p hpm).trans (by omega)))

private theorem cellwise_cost {t : Finset (Pol (b+a))} (ht : 2 * levelCost t ≤ (D + A + 2)^cadExponent N)
    (hm : m ≤ 2) (hA : b + a + 3 ≤ A) {X : Set (RealSpace (b+m+a))}
    (hX : Cellwise b m a A t X) :
    Psi (b+m) (Formula.front (Nat.le_add_right (b+m) a) '' X) A
      ((A + 3) * (D + A + 2)^cadExponent N) := by
  have hx : Psi (b+m+a) X A (2 * levelCost t + (range (region t)).ncard * A) := by
    apply glue_cost t (testIndex b m a) (by omega)
    intro y
    obtain ⟨E, hE, he⟩ := hX y
    let h : m + a ≤ b + m + a := by omega
    exact ⟨back h ⁻¹' E, (Formula.first_many h E hE).enlarge (by omega) le_rfl, he⟩
  apply Formula.project_many
  refine hx.enlarge le_rfl ?_
  have hc := count_le_cost t
  have hle : (range (region t)).ncard ≤ (D + A + 2)^cadExponent N := by omega
  have := Nat.mul_le_mul_right A hle
  nlinarith

/-- First choose a single partition compatible with every permitted
domain formula and all slot tests. Then assemble arbitrary value
relations of the stated cost, chosen independently on its cells. -/
theorem quantified_assembly (hk : b+a ≤ N) {s : Finset (Pol N)} {p : Finset (Pol a)}
    (hs : ListBound s D) (hp : ListBound p A) (hm : m ≤ 2) (hA : b + a + 3 ≤ A) :
    ∃ t : Finset (Pol (b+a)), Cylindrical t ∧
      (∀ x y, y ∈ region t x → SameTruth s x y ∧
        back (Nat.le_add_left a b) y ∈ region p (back (Nat.le_add_left a b) x)) ∧
      ∀ X, Cellwise b m a A t X →
        Psi (b+m) (Formula.front (Nat.le_add_right (b+m) a) '' X) A
          ((A + 3) * (D + A + 2)^cadExponent N) := by
  obtain ⟨T, ht, hb⟩ := SignTower.build _ (budget_slots hk hs hp)
  let t := T.tests (b+a)
  have hh : 2 * levelCost t ≤ (D + A + 2)^cadExponent N :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (levelCost_le hk (hb _ hk))
  refine ⟨t, T.cylindrical _ hk, ?_, fun _ => cellwise_cost hh hm hA⟩
  intro x y hy
  refine ⟨fun f hf => T.invariant f ((hf.trans Finset.subset_union_left).trans ht) _ _ hy, ?_⟩
  intro q hq
  have he := T.prefix_sign hk (rename (rightIndex (Nat.le_add_left a b)) q)
    (ht (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))) hy
  rw [eval_rename, eval_rename] at he
  exact he

end SharpPeriods.Boxes
