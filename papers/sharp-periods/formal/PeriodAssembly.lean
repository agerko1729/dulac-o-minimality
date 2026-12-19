module

public import PeriodDegree
public import SharpLN.PolynomialPatches
public import SharpLN.TupleSigns

@[expose] public section

/-!
# Assembling graphs over a sign-invariant partition (§4.7)

The common sign family is enlarged once, before any cellwise choice
of a transported branch. For each realized region the input to the
assembly theorem is a certified value relation on the slot space.
The expensive variables are then projected out.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Formula
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (ListBound region power patchExponent)

namespace SharpPeriods.Boxes

variable {a b m n k A D F : ℕ}

private theorem finite_cost {ι : Type} (s : Finset ι) (X : ι → Set (RealSpace n)) (hn : n ≤ F)
    (h : ∀ i ∈ s, Psi n (X i) F D) :
    Psi n (⋂ i ∈ s, X i) F (s.card * D) ∧ Psi n (⋃ i ∈ s, X i) F (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : Pol n) = univ := by ext; simp [zeros]
    have hu := (Cost.poly (A := Leaves) (0 : Pol n)).enlarge hn le_rfl
    simpa [he] using And.intro hu hu.compl
  | @insert i s hi ih =>
    obtain ⟨hl, hr⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hx := h i (Finset.mem_insert_self _ _)
    rw [Finset.set_biInter_insert, Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi,
      Nat.succ_mul]
    exact ⟨(hx.inter hl).enlarge (by omega) (by omega), (hx.union hr).enlarge (by omega) (by omega)⟩

private theorem region_cost {s : Finset (Pol k)} (h : ListBound s D) (y : RealSpace k)
    (σ : Fin k → Fin n) :
    Psi n {x | x ∘ σ ∈ region s y} (n + 1) (D * (D + 2)) := by
  let op (p : Pol k) : Comparison :=
    if 0 < eval y p then .positive else if eval y p = 0 then .zero else .negative
  let X := fun p => signLiteral (op p) (rename σ p)
  have hc (p : Pol k) (hp : p ∈ s) : Psi n (X p) (n + 1) (D + 2) :=
    (literal_cost _ _).enlarge le_rfl
      (Nat.add_le_add_right ((totalDegree_rename_le σ p).trans (h.degree _ hp)) _)
  have he : {x : RealSpace n | x ∘ σ ∈ region s y} = ⋂ p ∈ s, X p := by
    ext x
    simp only [region, SmoothSA.SameSigns, mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun p => forall_congr' fun _ => ?_
    unfold X op
    split <;> try split
    all_goals simp only [signLiteral, zeros, mem_ofPred_eq, eval_rename]
    all_goals grind
  rw [he]
  exact (finite_cost s X (by omega) hc).1.enlarge le_rfl (Nat.mul_le_mul_right _ h.card)

private theorem exponents (k : ℕ) :
    patchExponent k + 2 * power k + 2 ≤ cadExponent k := by
  have hk := Presentation.Arity.index_le_power (by decide : 2 ≤ 10) k
  have h : patchExponent k ≤ 12 * power k ^ 2 := calc
    _ ≤ (3 * power k) * (4 * power k) := by
      unfold patchExponent power FiberDescent.componentExponent
      apply Nat.mul_le_mul <;> omega
    _ = _ := by ring
  have hs : power k ^ 2 ≤ 1000 ^ k := by
    unfold power
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 16 * power k ^ 2 := by have := (show 0 < power k by unfold power; positivity); nlinarith
    _ ≤ 16 * 1000 ^ k := Nat.mul_le_mul_left _ hs
    _ ≤ cadExponent k := by unfold cadExponent; rw [pow_add]; omega

private theorem assembly_budget {N : ℕ} (hN : N ≤ (D + A + 2) ^ patchExponent k) :
    N * (Delineation.price k (D + A) * (Delineation.price k (D + A) + 2) + A) ≤
      (A + 3) * (D + A + 2) ^ cadExponent k := by
  let B := D + A + 2
  let P := Delineation.price k (D + A)
  have hB : 2 ≤ B := by unfold B; omega
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have ht : P * (P + 2) + A ≤ (A + 3) * P ^ 2 := by
    have : A ≤ A * P ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  calc
    _ ≤ B ^ patchExponent k * ((A + 3) * P ^ 2) := Nat.mul_le_mul hN ht
    _ = (A + 3) * B ^ (patchExponent k + 2 * power k) := by
      change B ^ patchExponent k * ((A + 3) * (B ^ power k) ^ 2) = _
      rw [pow_add, mul_comm 2, pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by have := exponents k; omega))

/-- Coordinate order is parameters, values, slots. Discard the value
coordinates for the semialgebraic tests. -/
def testIndex (b m a : ℕ) : Fin (b + a) → Fin (b + m + a) :=
  Fin.append (fun i => (i.castAdd m).castAdd a) (Fin.natAdd (b + m))

/-- The branch can use different relations on different cells. Off the
coefficient graph take the empty relation. -/
def Cellwise (b m a A : ℕ) (t : Finset (Pol (b + a))) (X : Set (RealSpace (b + m + a))) : Prop :=
  ∀ y : RealSpace (b + a), ∃ E : Set (RealSpace (m + a)), Psi (m + a) E (A - b) A ∧
    ∀ x, x ∘ testIndex b m a ∈ region t y →
      (x ∈ X ↔ back (show m + a ≤ b + m + a by omega) x ∈ E)

/-- A common cylindrical refinement for the input sign tests, followed
by the exact expression bound in §4.7 for every cellwise presentation. -/
theorem assembly {s : Finset (Pol (b + a))} (hs : ListBound s (D + A))
    (hm : m ≤ 2) (hA : b + a + 3 ≤ A) :
    ∃ t : Finset (Pol (b + a)), s ⊆ t ∧ Delineation.Cylindrical t ∧
      ∀ X, Cellwise b m a A t X →
        Psi (b + m) (Formula.front (Nat.le_add_right (b + m) a) '' X) A
          ((A + 3) * (D + A + 2) ^ cadExponent (b + a)) := by
  classical
  obtain ⟨t, ht, hb, hc⟩ := Delineation.cylindrical s hs
  refine ⟨t, ht, hc, ?_⟩
  intro X hX
  let I := range (region t)
  obtain ⟨hf, hN⟩ := encard_le_coe_iff_finite_ncard_le.mp
    ((Delineation.region_count hb).trans (Nat.cast_le.mpr (Delineation.patchPrice (b + a) (D + A))))
  let _ : Fintype I := hf.fintype
  let P := Delineation.price (b + a) (D + A)
  choose y hy using fun i : I => i.property
  let part (i : I) := {x | x ∘ testIndex b m a ∈ i.val} ∩ X
  have hpart (i : I) : Psi (b + m + a) (part i) A (P * (P + 2) + A) := by
    obtain ⟨E, hE, he⟩ := hX (y i)
    have hr := region_cost hb (y i) (testIndex b m a)
    have hv := first_many (show m + a ≤ b + m + a by omega) E hE
    have heq : part i = {x | x ∘ testIndex b m a ∈ region t (y i)} ∩
        back (show m + a ≤ b + m + a by omega) ⁻¹' E := by
      unfold part
      rw [← hy i]
      ext x
      exact and_congr_right (he x)
    rw [heq]
    exact (hr.inter hv).enlarge (by omega) le_rfl
  have hun : X = ⋃ i ∈ (Finset.univ : Finset I), part i := by
    ext x
    simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
    constructor
    · exact fun hx => ⟨⟨_, mem_range_self _⟩, Delineation.reg_refl t _, hx⟩
    · rintro ⟨i, _, hx⟩
      exact hx
  have hn : (Finset.univ : Finset I).card ≤ (D + A + 2) ^ patchExponent (b + a) := by
    simpa [I, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hN
  have hcost := (finite_cost Finset.univ part (by omega) (fun i _ => hpart i)).2
  rw [← hun] at hcost
  exact project_many _ X (hcost.enlarge le_rfl (assembly_budget hn))

end SharpPeriods.Boxes
