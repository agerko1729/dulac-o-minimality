module

public import SharpLN.CompactCellData

@[expose] public section

/-!
# Finite indices of the compact induction (§8)

The geometry can use subfamilies and disjoint unions
of index types. Conversion to a finite list of parts
is done only after their compatibility is checked.
-/

namespace SharpLN.Presentation.CompactInduction

open LN Set Arity

set_option autoImplicit false

noncomputable section

variable {H : ℕ → ℕ} {b f g m n : ℕ} {R : Blocks} {X : Finset (Compact n)}
variable {S : Set (RealSpace n)} {ι : Type*} [Fintype ι]

def Cover.ofIndex (hm : Fintype.card ι ≤ b^f) (V : ι → Set (RealSpace n))
    (hp : ∀ i, Piece R b f (V i)) (hbase : ∀ i, BasePiece R b f (V i))
    (hc : ∀ x ∈ S, ∃ i, x ∈ V i)
    (hd : ∀ i K, K ∈ X → V i ⊆ (K : Set (RealSpace n)) ∨ Disjoint (V i) (K : Set (RealSpace n))) :
    Cover R b f X S := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hm,fun i => V (e i),fun i => hp _,fun i => hbase _,?_,fun i => hd _⟩
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  exact ⟨e.symm i,by simpa using hi⟩

theorem card_sigma {w : ι → ℕ} {k : ℕ} (hw : ∀ i, w i ≤ k) :
    Fintype.card (Σ i, Fin (w i)) ≤ Fintype.card ι*k := calc
  _ = ∑ i, w i := by simp [Fintype.card_sigma]
  _ ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => hw i
  _ = _ := by simp

theorem mul_bound (H : ℕ → ℕ) (hb : 2 ≤ b) {a c : ℕ} (ha : a ≤ b^f) (hc : c ≤ b^f) :
    a*c+2 ≤ b^grow H f := by
  have hi := Nat.mul_le_mul ha hc
  have hh := expand_product H hb f
  have hp : 1 ≤ b^f * b^f := by
    have h : 1 ≤ b^f := Nat.one_le_pow _ _ (by omega)
    exact Nat.mul_le_mul h h
  omega

theorem combine (H : ℕ → ℕ) (hb : 2 ≤ b) (hm : m ≤ b^f)
    (T : Fin m → Set (RealSpace n)) (hc : ∀ x ∈ S, ∃ i, x ∈ T i)
    (h : ∀ i, Nonempty (Cover R b f X (T i))) : Nonempty (Cover R b (grow H f) X S) := by
  let C i := (h i).some
  let I := Σ i, Fin (C i).m
  have hi : Fintype.card I ≤ b^grow H f := calc
    _ ≤ m*b^f := by simpa only [Fintype.card_fin] using card_sigma (fun i => (C i).count)
    _ ≤ _ := (Nat.le_add_right _ 2).trans (mul_bound H hb hm le_rfl)
  let V (i : I) := (C i.1).part i.2
  refine ⟨.ofIndex hi V (fun i => ((C i.1).piece i.2).mono hb (grow_le _ _))
    (fun i => ((C i.1).base i.2).mono hb (grow_le _ _)) ?_ (fun i => (C i.1).compatible i.2)⟩
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  obtain ⟨j,hj⟩ := (C i).covers x hi
  exact ⟨⟨i,j⟩,hj⟩

theorem Cover.same (P : Cover R b f X S) (i : Fin P.m) {K : Compact n} (hK : K ∈ X)
    {x y : RealSpace n} (hx : x ∈ P.part i) (hy : y ∈ P.part i) : x ∈ K ↔ y ∈ K := by
  rcases P.compatible i K hK with h | h
  · exact iff_of_true (h hx) (h hy)
  · exact iff_of_false (Set.disjoint_left.mp h hx) (Set.disjoint_left.mp h hy)

/-- Run the lower-arity induction on a possibly repeated
array of tests. -/
def testFamily (K : ι → Compact n) : Finset (Compact n) := by
  classical exact Finset.univ.image K

theorem mem_testFamily (K : ι → Compact n) (i : ι) : K i ∈ testFamily K := by
  classical simp [testFamily]

theorem Ready.array {k d : ℕ} (h : Ready R H b n d) (hk : k ≤ n)
    (T : ι → Compact k) (hroom : k+2 ≤ f) (hc : Fintype.card ι ≤ b^f) (ht : ∀ i, Fits R b f (T i)) :
    Nonempty (Cover R b (iter H f d) (testFamily T) (openBox k)) := by
  classical
  apply h k hk f hroom (testFamily T)
  · exact Finset.card_image_le.trans hc
  · intro L hL
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    exact ht j

end

end SharpLN.Presentation.CompactInduction
