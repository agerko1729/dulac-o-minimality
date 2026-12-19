module

public import FamilyLayers

/-! # Vertical cells and fibrewise frontiers -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Strata.Family
open Question Orders
open FamilyQuestion (fibre)
open AlgebraicSections (band row rank row_named row_unique)

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ] [Orders.Field L]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {b c : ℕ} {E : Set (A × ℝ)} {B : Set ((A × ℝ) × ℝ)} {ι : Type}

/-- Closure is taken after fixing a parameter and before fixing a vertical line. -/
def onLine (V : A × Plane → Plane) (W : ι → Set (A × Plane)) :
    (Bool × Bool) ⊕ ι → Set ((A × ℝ) × ℝ)
  | .inl i => assoc ⁻¹' labels V i
  | .inr i => assoc ⁻¹' family (fun a => closure (fibre (W i) a))

theorem onLine_named {V : A × Plane → Plane} {W : ι → Set (A × Plane)}
    (hv : Orders.Map L V) (hw : ∀ i, Defined L (W i)) :
    ∀ i, Defined L (onLine V W i)
  | .inl i => assoc_named.test (labels_named hv i)
  | .inr i => assoc_named.test (hw i).slice_closure

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem vertical_agrees {V : A × Plane → Plane} {W : ι → Set (A × Plane)}
    {a : A} {x : ℝ} {D H : Set Plane}
    (hf : (fibre (rims (onLine V W)) (a,x)).Finite)
    (hd : D ∈ verticals x (fibre (rims (onLine V W)) (a,x)))
    (hh : H ∈ range (labels (atParam V a)) ∪ closure '' cells W a) : agreesOn D H := by
  obtain ⟨i,he⟩ : ∃ i, fibre H x = fibre (onLine V W i) (a,x) := by
    rcases hh with ⟨i,rfl⟩ | ⟨_,⟨_,i,rfl⟩,rfl⟩
    · exact ⟨.inl i,by rw [← labels_at]; rfl⟩
    exact ⟨.inr i,rfl⟩
  rcases hd with ⟨y,_,rfl⟩ | ⟨I,hi,rfl⟩
  · exact fun _ hp _ hq k => (hp.trans hq.symm) ▸ k
  rintro ⟨u,y⟩ ⟨hu,hy⟩ ⟨w,z⟩ ⟨hw,hz⟩ hm
  change u = x at hu
  change w = x at hw
  subst u
  subst w
  exact agrees (S := fibre H x) (intervals_open hf hi).2.1
    (fun t h k => intervals_sub hi h ⟨i,he ▸ k⟩) hy hz hm

abbrev LineIndex (c : ℕ) := Fin c ⊕ Fin (c+1)

def lineCell (E : Set (A × ℝ)) : LineIndex c → Set (A × ℝ)
  | .inl i => row E i
  | .inr j => gap E j

theorem lineCell_named (he : Defined L E) (hf : ∀ a, (fibre E a).Finite) :
    ∀ i : LineIndex c, Defined L (lineCell E i)
  | .inl i => row_named he hf i
  | .inr j => gap_named he hf j

def vertical (E : Set (A × ℝ)) (B : Set ((A × ℝ) × ℝ)) (j : Fin b × LineIndex c) :=
  {p : A × Plane | (p.1,p.2.1) ∈ row E j.1 ∧ ((p.1,p.2.1),p.2.2) ∈ lineCell B j.2}

theorem vertical_named (he : Defined L E) (hf : ∀ a, (fibre E a).Finite)
    (hd : Defined L B) (hg : ∀ w, (fibre B w).Finite) (j : Fin b × LineIndex c) :
    Defined L (vertical E B j) := by
  let p := Orders.Map.var (L := L) (X := A × Plane)
  exact ((p.fst.pair p.snd.fst).test (row_named he hf j.1)).inter
    (unassoc_named.test (lineCell_named hd hg j.2))

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
theorem vertical_eq (hf : ∀ a, (fibre E a).Finite) (hg : ∀ w, (fibre B w).Finite)
    (a : A) (hb : (fibre E a).ncard ≤ b) (hc : ∀ x, (fibre B (a,x)).ncard ≤ c) :
    cells (vertical (b := b) (c := c) E B) a = ⋃ x ∈ fibre E a, verticals x (fibre B (a,x)) := by
  have he (i : Fin b) (j : LineIndex c) {x : ℝ} (hx : x ∈ fibre (row E i) a) :
      fibre (vertical E B (i,j)) a = {x} ×ˢ fibre (lineCell B j) (a,x) := by
    ext ⟨z,y⟩
    change (z ∈ fibre (row E i) a ∧ y ∈ fibre (lineCell B j) (a,z)) ↔
      z = x ∧ y ∈ fibre (lineCell B j) (a,x)
    rw [(row_unique hf _ a).eq_singleton_of_mem hx]
    simp only [mem_singleton_iff]
    exact and_congr_right fun e => by rw [e]
  have hp (x y : ℝ) (j : Fin c) (hy : y ∈ fibre (row B j) (a,x)) :
      {x} ×ˢ fibre (lineCell B (.inl j)) (a,x) = {(x,y)} := by
    rw [lineCell,(row_unique hg _ _).eq_singleton_of_mem hy,singleton_prod_singleton]
  ext H
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,⟨i,j⟩,rfl⟩
    obtain ⟨hx,hy⟩ := h
    rw [he i j hx]
    refine mem_iUnion₂_of_mem (show x ∈ fibre E a from hx.1) ?_
    rcases j with j | j
    · exact .inl ⟨y,hy.1,(hp x y j hy).symm⟩
    exact .inr ⟨_,⟨⟨y,hy⟩,j.val,rfl⟩,rfl⟩
  intro h
  obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp h
  let i : Fin b := ⟨_,(AlgebraicSections.rank_lt (hf a) hx).trans_le hb⟩
  have hi : x ∈ fibre (row E i) a := ⟨hx,rfl⟩
  refine ⟨vertical_nonempty hd,?_⟩
  rcases hd with ⟨y,hy,rfl⟩ | ⟨I,hI,rfl⟩
  · let j : Fin c := ⟨_,(AlgebraicSections.rank_lt (hg _) hy).trans_le (hc x)⟩
    exact ⟨(i,.inl j),(he i (.inl j) hi).trans (hp x y j ⟨hy,rfl⟩)⟩
  obtain ⟨j,rfl⟩ := gap_index (hg _) (hc x) hI
  exact ⟨(i,.inr j),he i (.inr j) hi⟩

end Speissegger.Strata.Family
