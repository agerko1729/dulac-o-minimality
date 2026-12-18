module

public import SharpLN.CoordinateRanks
public import SharpLN.ContactModels
public import SharpLN.SmoothColorPartition
public import SharpLN.PolynomialPatches

@[expose] public section

/-!
# Effective tangent tests without determinants (§6)

For each subset of ambient coordinates and one more coordinate,
ask if a tangent vector in the modeled kernel can have a nonzero
additional entry while all those in the subset vanish. Only one
block of variables needs elimination. The number of subsets is
charged to format alone.
-/

namespace SharpLN.Presentation

open LN Set SmoothSA FiberDescent Ordinary

set_option autoImplicit false

noncomputable section

def eliminationPower (n : ℕ) := Delineation.power (n+1)

theorem eliminationPower_primrec : Primrec eliminationPower := Delineation.power_primrec.comp Primrec.succ

theorem eliminate_sharp : Eliminate (sharp eliminationPower) := Delineation.eliminate

def pairPower (n : ℕ) := blockPower eliminationPower n n

theorem pairPower_primrec : Primrec pairPower :=
  (blockPower_primrec eliminationPower_primrec).comp .id .id

variable {m d D : ℕ}

abbrev PairVars (m : ℕ) := Fin m ⊕ Fin m

theorem exists_pair {S : Set (PairVars m → ℝ)} (hs : SignBudget id S d) :
    Signs (existsBlock S) ((d+2)^pairPower m) := by
  unfold pairPower Signs
  simpa only [Fintype.card_fin] using eliminate_sharp.exists_sharp hs

theorem pair_left : BExprs 1 (fun u : PairVars m → ℝ => u ∘ Sum.inl) := fun i => BExpr.var (.inl i : PairVars m)

theorem pair_right : BExprs 1 (fun u : PairVars m → ℝ => u ∘ Sum.inr) := fun i => BExpr.var (.inr i : PairVars m)

private theorem mask_cost (a : CoordinateRanks.Label m) :
    SignBudget id {u : PairVars m → ℝ | (∀ i ∈ a.1, u (.inr i) = 0) ∧ u (.inr a.2) ≠ 0}
      (m+1) := by
  classical
  let p (i : Fin m) : MvPolynomial (PairVars m) ℝ := MvPolynomial.X (.inr i)
  refine ⟨Finset.univ.image p,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro q hq
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hq
    simp [p]
  · intro x y he
    have hh (i) : x (.inr i) = 0 ↔ y (.inr i) = 0 := by
      simpa [p] using (he (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2
    exact and_congr (forall_congr' fun i => forall_congr' fun _ => hh i) (not_congr (hh a.2))

namespace ContactModel

variable {W H : Set (RealSpace m)} (P : ContactModel W H d)

def color : Color m (CoordinateRanks.Label m → Prop) :=
  fun x L => CoordinateRanks.label (L ⊓ (P.field x).ker)

theorem label_cost (T : SmoothSA.Patch m D) (hr : T.r ≤ m) (hW : T.source ⊆ W)
    (hd : d ≤ D) (hm : m ≤ D) (a : CoordinateRanks.Label m) :
    Signs {x | x ∈ T.source ∧ P.color x (T.plane x) a} ((D+2)^(4*pairPower m)) := by
  let x := fun u : PairVars m → ℝ => u ∘ Sum.inl
  let v := fun u : PairVars m → ℝ => u ∘ Sum.inr
  let S := {u | (x u ∈ T.source ∧ v u ∈ T.plane (x u)) ∧
    (P.test (x u) (v u) = 0 ∧ (∀ i ∈ a.1, v u i = 0) ∧ v u a.2 ≠ 0)}
  have hs : SignBudget id S (D+(T.r+(D+1))+(m+d+(m+1))) :=
    budget_inter (budget_inter (pair_left.budget T.cost) (T.plane_cost pair_left pair_right))
      (budget_inter (P.kernel_cost pair_left pair_right) (mask_cost a))
  have he : {x | x ∈ T.source ∧ P.color x (T.plane x) a} = existsBlock S := by
    ext z
    constructor
    · rintro ⟨hz,w,⟨⟨hw,hw'⟩,hi⟩,hj⟩
      exact ⟨w,⟨hz,hw⟩,(P.kernel z (hW hz) w).mp hw',hi,hj⟩
    · rintro ⟨w,⟨hz,hw⟩,hw',hi,hj⟩
      exact ⟨hz,w,⟨⟨hw,(P.kernel z (hW hz) w).mpr hw'⟩,hi⟩,hj⟩
  rw [he,pow_mul]
  apply (exists_pair hs).mono
  apply Nat.pow_le_pow_left
  nlinarith [Nat.zero_le (D^2),Nat.zero_le (D^3),Nat.zero_le (D^4)]

def labelPower (m : ℕ) := 2^m*m+4*pairPower m

theorem labelPower_primrec : Primrec labelPower :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id) .id)
    (Primrec.nat_mul.comp (.const 4) pairPower_primrec)

def patchPower (m : ℕ) := colorCost Delineation.patchExponent m (labelPower m)

theorem patchPower_primrec : Primrec patchPower :=
  (colorCost_primrec Delineation.patchExponent_primrec).comp .id labelPower_primrec

theorem colored {S : Set (RealSpace m)} (hS : S ⊆ W) (hs : Signs S D) (hd : d ≤ D) (hm : m ≤ D) :
    Colored P.color S ((D+2)^patchPower m) := by
  have hh : TestCost S P.color D (Fintype.card (CoordinateRanks.Label m) + 4*pairPower m) :=
    TestCost.of_tests (fun _ hD T hr ht a => P.label_cost T hr (ht.trans hS) (hd.trans hD) (hm.trans hD) a)
  have hi : Fintype.card (CoordinateRanks.Label m) = 2^m*m := by simp [CoordinateRanks.Label]
  rw [hi] at hh
  exact colored_of_labeled Delineation.labeledCover hs hh

end ContactModel

end

end SharpLN.Presentation
