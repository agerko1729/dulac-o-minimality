module

public import SharpPfaffian.Geometry.SignKernels
public import SharpLN.AmbientSheets
public import SharpLN.CompactPatchSigns

@[expose] public section

/-!
# Coloring smooth sign patches for every prefix

Extend the single kernel test of `SharpLN.ContactLabels` to
the empty prefix and every longer prefix. This also applies
when the kernels have semialgebraic tests.
-/

namespace SharpLN.Triangular

open LN Presentation Set SmoothSA FiberDescent Ordinary

set_option autoImplicit false

noncomputable section

variable {m d D : ℕ} {W : Set (RealSpace m)} (P : Model W)

abbrev Labels (m : ℕ) := Fin (m+1) × CoordinateRanks.Label m

def color : Color m (Labels m → Prop) :=
  fun x L a => CoordinateRanks.label (L ⊓ (P.field a.1.val x).ker) a.2

def signPatch (T : SmoothSA.Patch m D) (hT : T.source ⊆ W) (hc : T.constant (color P)) : Patch P where
  source := T.source
  subset := hT
  plane := T.plane
  charts _ hx := ⟨m,patch_sheet T hx⟩
  labels j hj x hx y hy := funext fun a => congrFun (hc x hx y hy) (⟨j,by omega⟩,a)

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

private def pair (u : PairVars m → ℝ) := join (u ∘ Sum.inl,u ∘ Sum.inr)

private theorem pair_exprs : BExprs 1 (pair (m := m)) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simpa only [pair,join,Fin.append_left] using pair_left i
  · simpa only [pair,join,Fin.append_right] using pair_right i

private theorem sign_family {X : Fin m → Set (RealSpace (m+m))} (hX : ∀ i, Signs (X i) d) (j : ℕ) :
    Signs {u | ∀ i : Fin m, i.val < j → u ∈ X i} (m*d) := by
  classical
  let U := fun i : Fin m => if i.val < j then (X i)ᶜ else ∅
  have hc (i) : Signs (U i) d := by
    by_cases hi : i.val < j
    · simpa only [U,ite_eq_left hi] using (hX i).compl
    · rw [show U i = ∅ by simp [U,hi]]
      exact empty_budget
  have h : Signs (⋃ i, U i) (m*d) := by
    simpa only [Fintype.card_fin] using budget_union hc
  have he : {u | ∀ i : Fin m, i.val < j → u ∈ X i} = (⋃ i, U i)ᶜ := by
    ext u
    simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion,not_exists]
    refine forall_congr' fun i => ?_
    by_cases hi : i.val < j <;> simp [U,hi]
  rw [he]; exact h.compl

theorem label_cost (h : SignKernels P d) (T : SmoothSA.Patch m D) (hr : T.r ≤ m) (hW : T.source ⊆ W)
    (hd : d ≤ D) (hm : m ≤ D) (a : Labels m) :
    Signs {x | x ∈ T.source ∧ color P x (T.plane x) a} ((D+2)^(4*pairPower m)) := by
  choose X hc he using h
  let x := fun u : PairVars m → ℝ => u ∘ Sum.inl
  let v := fun u : PairVars m → ℝ => u ∘ Sum.inr
  let S := {u | (x u ∈ T.source ∧ v u ∈ T.plane (x u)) ∧
    ((∀ i : Fin m, i.val < a.1.val → pair u ∈ X i) ∧ (∀ i ∈ a.2.1, v u i = 0) ∧ v u a.2.2 ≠ 0)}
  have hs : SignBudget id S (D+(T.r+(D+1))+(m*d+(m+1))) :=
    budget_inter (budget_inter (pair_left.budget T.cost) (T.plane_cost pair_left pair_right))
      (budget_inter (pair_exprs.budget (sign_family hc a.1.val)) (mask_cost a.2))
  have hh : {x | x ∈ T.source ∧ color P x (T.plane x) a} = existsBlock S := by
    ext z
    constructor
    · rintro ⟨hz,w,⟨hw,hi⟩,hj⟩
      obtain ⟨hw,he'⟩ := (P.mem_plane T.plane _ _ _).mp hw
      exact ⟨w,⟨hz,hw⟩,fun i h => (he i z (hW hz) w).mpr (he' i h),hi,hj⟩
    · rintro ⟨w,⟨hz,hw⟩,he',hi,hj⟩
      exact ⟨hz,w,⟨(P.mem_plane T.plane _ _ _).mpr
        ⟨hw,fun i h => (he i z (hW hz) w).mp (he' i h)⟩,hi⟩,hj⟩
  rw [hh,pow_mul]
  apply (exists_pair hs).mono
  apply Nat.pow_le_pow_left
  have := Nat.mul_le_mul hm hd
  nlinarith [Nat.zero_le (D^2),Nat.zero_le (D^3),Nat.zero_le (D^4)]

def labelPower (m : ℕ) := (m+1)*(2^m*m)+4*pairPower m

theorem labelPower_primrec : Primrec labelPower :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp .succ
    (Primrec.nat_mul.comp ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) .id) .id))
    (Primrec.nat_mul.comp (.const 4) pairPower_primrec)

def patchPower (m : ℕ) := colorCost Delineation.patchExponent m (labelPower m)

theorem patchPower_primrec : Primrec patchPower :=
  (colorCost_primrec Delineation.patchExponent_primrec).comp .id labelPower_primrec

theorem colored (h : SignKernels P d) {S : Set (RealSpace m)} (hS : S ⊆ W) (hs : Signs S D)
    (hd : d ≤ D) (hm : m ≤ D) : Colored (color P) S ((D+2)^patchPower m) := by
  have hh : TestCost S (color P) D (Fintype.card (Labels m) + 4*pairPower m) :=
    TestCost.of_tests (fun _ hD T hr ht a => label_cost P h T hr (ht.trans hS) (hd.trans hD) (hm.trans hD) a)
  have hi : Fintype.card (Labels m) = (m+1)*(2^m*m) := by simp [Labels,CoordinateRanks.Label]
  rw [hi] at hh
  exact colored_of_labeled Delineation.labeledCover hs hh

end
end SharpLN.Triangular
