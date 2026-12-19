module

public import PeriodAssembly

@[expose] public section

/-!
# The cost of realized polynomial sign conditions

We charge each distinct polynomial once per sign condition. A common
refinement may be reused for different restrictions, including a union
of connected components. These bounds use only ordered-field operations.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Formula
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region power patchExponent)

namespace SharpPeriods.Boxes

variable {n k N F D : ℕ} {L : Assignment}

/-- The positive budget of §1.1. The total degree of zero is zero. -/
def testBudget (s : Finset (Pol n)) : ℕ := 1 + ∑ p ∈ s, (1 + p.totalDegree)

theorem testBudget_pos (s : Finset (Pol n)) : 0 < testBudget s := by
  unfold testBudget
  omega

theorem listBound_of_budget (s : Finset (Pol n)) : ListBound s (testBudget s) := by
  unfold testBudget
  constructor
  · have h := Finset.sum_le_sum (s := s) (fun p _ => show 1 ≤ 1 + p.totalDegree by omega)
    simpa using h.trans (Nat.le_add_left _ 1)
  · intro p hp
    have h := Finset.single_le_sum (f := fun q : Pol n => 1 + q.totalDegree)
      (fun _ _ => Nat.zero_le _) hp
    omega

theorem testBudget_le {s : Finset (Pol n)} (hs : ListBound s D) :
    testBudget s ≤ (D + 1)^2 := by
  have h : ∑ p ∈ s, (1 + p.totalDegree) ≤ s.card * (1 + D) := by
    simpa using Finset.sum_le_sum (s := s) (fun p hp => Nat.add_le_add_left (hs.degree p hp) 1)
  have h' := h.trans (Nat.mul_le_mul_right _ hs.card)
  unfold testBudget
  nlinarith

/-- The number of different sign conditions times the budget of one.
This counts repetitions between cells. -/
def levelCost (s : Finset (Pol n)) := (range (region s)).ncard * testBudget s

theorem regions_finite (s : Finset (Pol n)) : (range (region s)).Finite :=
  (encard_le_coe_iff_finite_ncard_le.mp (Delineation.region_count (listBound_of_budget s))).1

private theorem exponents (N : ℕ) :
    N + 3 + patchExponent N + 2 * power N ≤ cadExponent N := by
  have hN : N + 1 ≤ power N := Presentation.Arity.index_le_power (by decide : 2 ≤ 10) N
  have h : patchExponent N ≤ 12 * power N ^ 2 := calc
    _ ≤ (3 * power N) * (4 * power N) := by
      unfold patchExponent FiberDescent.componentExponent
      apply Nat.mul_le_mul <;> omega
    _ = _ := by ring
  have hs : power N ^ 2 ≤ 1000 ^ N := by
    unfold power
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 20 * power N ^ 2 := by nlinarith
    _ ≤ 20 * 1000 ^ N := Nat.mul_le_mul_left _ hs
    _ ≤ cadExponent N := by unfold cadExponent; rw [pow_add]; omega

/-- Reserve room for all levels and for writing strict inequalities
as projected polynomial equations. -/
theorem levelCost_le {s : Finset (Pol n)} (hn : n ≤ N)
    (hs : ListBound s (Delineation.price N D)) :
    (N + 1) * (2 * levelCost s) ≤ (D + 2) ^ cadExponent N := by
  let B := D + 2
  let P := Delineation.price N D
  have hB : 2 ≤ B := by unfold B; omega
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hcnt : (range (region s)).ncard ≤ B ^ patchExponent N := by
    have h := (encard_le_coe_iff_finite_ncard_le.mp (Delineation.region_count hs)).2
    refine h.trans ((Nat.pow_le_pow_right (by omega) ?_).trans (Delineation.patchPrice N D))
    unfold FiberDescent.componentExponent
    omega
  have hcost : testBudget s ≤ 4 * P^2 := (testBudget_le hs).trans (by change (P+1)^2 ≤ _; nlinarith)
  have h₁ := Presentation.Arity.index_le_power hB N
  have h₂ : 8 ≤ B^3 := Nat.pow_le_pow_left hB 3
  calc
    _ ≤ B^N * (2 * (B^patchExponent N * (4 * P^2))) :=
      Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hcnt hcost))
    _ = B^N * 8 * B^patchExponent N * P^2 := by ring
    _ ≤ B^N * B^3 * B^patchExponent N * P^2 := by gcongr
    _ = B^(N + 3 + patchExponent N + 2 * power N) := by
      change _ * (B ^ power N)^2 = _
      rw [pow_add, pow_add, pow_add, mul_comm 2, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (exponents N)

theorem empty_cost (hn : n ≤ F) : Cost L n ∅ F 0 := by
  have he : zeros (1 : Pol n) = ∅ := by ext; simp [zeros]
  rw [← he]
  exact (Cost.poly _).enlarge hn (by simp)

theorem union_cost {ι : Type*} (s : Finset ι) (X : ι → Set (RealSpace n)) (d : ι → ℕ)
    (hn : n ≤ F) (h : ∀ i ∈ s, Cost L n (X i) F (d i)) :
    Cost L n (⋃ i ∈ s, X i) F (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty_cost (L := L) hn)
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    simpa only [max_self] using (h i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Writing signs after arbitrary coordinate substitution costs at
most twice the test budget and one temporary variable. -/
theorem signRegion_cost (s : Finset (Pol k)) (y : RealSpace k) (σ : Fin k → Fin n) :
    Cost L n {x | x ∘ σ ∈ region s y} (n + 1) (2 * testBudget s) := by
  let op (p : Pol k) : Comparison :=
    if 0 < eval y p then .positive else if eval y p = 0 then .zero else .negative
  let X := fun p => signLiteral (op p) (rename σ p)
  have hc (p : Pol k) : Cost L n (X p) (n + 1) (2 * (1 + p.totalDegree)) := by
    have hh := totalDegree_rename_le σ p
    exact (literal_cost _ _).enlarge le_rfl (by omega)
  have he : {x : RealSpace n | x ∘ σ ∈ region s y} = (⋃ p ∈ s, (X p)ᶜ)ᶜ := by
    ext x
    simp only [region, SmoothSA.SameSigns, mem_ofPred_eq, compl_iUnion, compl_compl, mem_iInter]
    refine forall_congr' fun p => forall_congr' fun _ => ?_
    unfold X op
    split <;> try split
    all_goals simp only [signLiteral, zeros, mem_ofPred_eq, eval_rename]
    all_goals grind
  rw [he]
  have hu := union_cost s (fun p => (X p)ᶜ) _ (Nat.le_succ n) (fun p _ => (hc p).compl)
  refine hu.compl.enlarge le_rfl ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (by unfold testBudget; omega)

/-- On each realized region there may be an independent relation.
Charge each relation only once and use the same test coordinates. -/
theorem glue_cost (s : Finset (Pol k)) (σ : Fin k → Fin n) (hn : n + 1 ≤ F)
    {X : Set (RealSpace n)}
    (h : ∀ y, ∃ E, Cost L n E F D ∧ ∀ x, x ∘ σ ∈ region s y → (x ∈ X ↔ x ∈ E)) :
    Cost L n X F (2 * levelCost s + (range (region s)).ncard * D) := by
  classical
  let I := range (region s)
  let _ : Fintype I := (regions_finite s).fintype
  choose y hy using fun i : I => i.prop
  let part (i : I) := {x | x ∘ σ ∈ i.val} ∩ X
  have hpart (i : I) : Cost L n (part i) F (2 * testBudget s + D) := by
    obtain ⟨E, hE, he⟩ := h (y i)
    have heq : part i = {x | x ∘ σ ∈ region s (y i)} ∩ E := by
      unfold part
      rw [← hy i]
      ext x
      exact and_congr_right (he x)
    rw [heq]
    exact ((signRegion_cost s (y i) σ).inter hE).enlarge (by omega) le_rfl
  have hun : X = ⋃ i ∈ (Finset.univ : Finset I), part i := by
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · exact fun hx => ⟨⟨_, mem_range_self _⟩, Delineation.reg_refl s _, hx⟩
    · rintro ⟨i, _, hx⟩
      exact hx
  rw [hun]
  refine (union_cost Finset.univ part _ (by omega) (fun i _ => hpart i)).enlarge le_rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
    nsmul_eq_mul, Nat.cast_id, levelCost, I]
  exact le_of_eq (by ring)

/-- Membership is determined by the signs of the specified tests. -/
def Invariant (s : Finset (Pol n)) (X : Set (RealSpace n)) : Prop :=
  ∀ x y, y ∈ region s x → (x ∈ X ↔ y ∈ X)

theorem Invariant.mono {s t : Finset (Pol n)} {X : Set (RealSpace n)}
    (h : Invariant s X) (hst : s ⊆ t) : Invariant t X :=
  fun x y hy => h x y (Delineation.reg_mono hst x hy)

theorem Invariant.component {s : Finset (Pol n)} {X : Set (RealSpace n)}
    (h : Invariant s X) (hc : Delineation.Cylindrical s) (x : RealSpace n) :
    Invariant s (connectedComponentIn X x) := by
  have step (y z : RealSpace n) (hz : z ∈ region s y) (hy : y ∈ connectedComponentIn X x) :
      z ∈ connectedComponentIn X x := by
    rw [connectedComponentIn_eq hy]
    refine (hc.connected y).subset_connectedComponentIn (Delineation.reg_refl s y) ?_ hz
    exact fun w hw => (h y w hw).mp (connectedComponentIn_subset X x hy)
  exact fun y z hz => ⟨step y z hz, step z y (Delineation.reg_symm hz)⟩

theorem Invariant.cost {s : Finset (Pol n)} {X : Set (RealSpace n)}
    (h : Invariant s X) (hn : n ≤ N) (hs : ListBound s (Delineation.price N D)) :
    Cost L n X (n + 1) ((D + 2)^cadExponent N) := by
  have hbound : 2 * levelCost s ≤ (D + 2)^cadExponent N :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (levelCost_le hn hs)
  refine (glue_cost s id (D := 0) le_rfl ?_).enlarge le_rfl (by simpa using hbound)
  intro y
  by_cases hy : y ∈ X
  · exact ⟨∅ᶜ, (empty_cost (Nat.le_succ n)).compl,
      fun x hx => iff_of_true ((h y x hx).mp hy) (by simp)⟩
  · exact ⟨∅, empty_cost (Nat.le_succ n),
      fun x hx => iff_of_false ((h y x hx).not.mp hy) (by simp)⟩

theorem sign_cost {X : Set (RealSpace n)} (hX : FiberDescent.SignBudget id X D) :
    Psi n X (n + 1) ((D + 2)^cadExponent n) := by
  obtain ⟨s, h₁, h₂, hs⟩ := hX
  obtain ⟨t, ht, hb, _⟩ := Delineation.cylindrical s ⟨h₁, h₂⟩
  exact ((show Invariant s X from hs).mono ht).cost le_rfl hb

theorem component_cost {X : Set (RealSpace n)} (hX : FiberDescent.SignBudget id X D)
    (x : RealSpace n) :
    Psi n (connectedComponentIn X x) (n + 1) ((D + 2)^cadExponent n) := by
  obtain ⟨s, h₁, h₂, hs⟩ := hX
  obtain ⟨t, ht, hb, hc⟩ := Delineation.cylindrical s ⟨h₁, h₂⟩
  exact (((show Invariant s X from hs).mono ht).component hc x).cost le_rfl hb

end SharpPeriods.Boxes
