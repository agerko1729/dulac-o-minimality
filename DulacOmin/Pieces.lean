module

public import DulacOmin.FamiliesDefinable

@[expose] public section

/-!
# Testing component membership using a finite cover

Enlarge each piece by its closure relative to the fibre. The enlarged
pieces remain preconnected. Two points are in different components iff
some bipartition of this finite cover separates them. This gives a single
formula in the parameter and both endpoints.
-/

noncomputable section
open Set Hilbert16.Interior.Bridge

namespace DulacOmin

variable {P X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def sliceAt (S : Set (P × X)) (p : P) : Set X := {x | (p,x) ∈ S}

/-- An ambient family covered by definable sets with preconnected fibres. -/
structure Pieces (T : Set Atom) (S : Set (P × X)) where
  Index : Type
  finite : Finite Index
  piece : Index → Set (P × X)
  definable : ∀ i, Definable T (piece i)
  cover : ∀ z, z ∈ S ↔ ∃ i, z ∈ piece i
  conn : ∀ i p, IsPreconnected (sliceAt (piece i) p)

variable {S : Set (P × X)} {T : Set Atom}

theorem Definable.slice_closure (hs : Definable T S) :
    Definable T {z : P × X | z.2 ∈ _root_.closure (sliceAt S z.1)} := by
  let k := DefMap.var (T := T) (X := ((P × X) × ℝ) × X)
  have h := (((k.fst.fst.fst.pair k.snd).test hs).inter
    ((k.fst.fst.snd.sub k.snd).quad.less (k.fst.snd.smul k.fst.snd))).ex
  have h' := ((Definable.positive.pull (ContinuousLinearMap.snd ℝ (P × X) ℝ)).imp h).every
  simp only [mem_closure_quad]
  exact h'

namespace Pieces

variable (K : Pieces T S)

def group (J : Set K.Index) (p : P) : Set X :=
  ⋃ i : J, closure (sliceAt (K.piece i) p)

theorem group_closed (J : Set K.Index) (p : P) : IsClosed (K.group J p) := by
  let _ := K.finite
  exact isClosed_iUnion_of_finite fun _ => isClosed_closure

theorem group_definable (J : Set K.Index) :
    Definable T {z : P × X | z.2 ∈ K.group J z.1} := by
  let _ := K.finite
  simp only [group, mem_iUnion, ofPred_exists]
  exact .finite_iUnion fun i => (K.definable i).slice_closure

theorem group_cover (J : Set K.Index) (p : P) :
    sliceAt S p ⊆ K.group J p ∪ K.group Jᶜ p := by
  intro x hx
  obtain ⟨i,hi⟩ := (K.cover (p,x)).mp hx
  by_cases hm : i ∈ J
  · exact Or.inl (mem_iUnion_of_mem (⟨i,hm⟩ : J) (subset_closure hi))
  · exact Or.inr (mem_iUnion_of_mem (⟨i,hm⟩ : ↥Jᶜ) (subset_closure hi))

theorem enlarged_conn (i : K.Index) (p : P) :
    IsPreconnected (sliceAt S p ∩ closure (sliceAt (K.piece i) p)) :=
  (K.conn i p).subset_closure
    (fun x hx => ⟨(K.cover (p,x)).mpr ⟨i,hx⟩,subset_closure hx⟩) inter_subset_right

/-- This partition of the indices separates the component from all others. -/
theorem component_group (p : P) (x : X) : ∃ J : Set K.Index,
    connectedComponentIn (sliceAt S p) x = sliceAt S p ∩ K.group J p ∧
    ∀ y ∈ sliceAt S p, y ∈ K.group J p → y ∉ K.group Jᶜ p := by
  let A := sliceAt S p
  let C := connectedComponentIn A x
  let J := {i | A ∩ closure (sliceAt (K.piece i) p) ⊆ C}
  have inc : A ∩ K.group J p ⊆ C := by
    rintro y ⟨hy,hj⟩
    obtain ⟨⟨i,hi⟩,h⟩ := mem_iUnion.mp hj
    exact hi ⟨hy,h⟩
  have exc : ∀ y ∈ C, y ∉ K.group Jᶜ p := by
    intro y hy h'
    obtain ⟨⟨i,hi⟩,h⟩ := mem_iUnion.mp h'
    apply hi
    change A ∩ closure (sliceAt (K.piece i) p) ⊆ connectedComponentIn A x
    rw [connectedComponentIn_eq hy]
    exact (K.enlarged_conn i p).subset_connectedComponentIn
      ⟨connectedComponentIn_subset A x hy,h⟩ inter_subset_left
  refine ⟨J,Subset.antisymm ?_ inc,fun y hy hj => exc y (inc ⟨hy,hj⟩)⟩
  intro y hy
  have hm := connectedComponentIn_subset A x hy
  exact ⟨hm,(K.group_cover J p hm).resolve_right (exc y hy)⟩

include K in
theorem finite_components (p : P) :
    (connectedComponentIn (sliceAt S p) '' sliceAt S p).Finite := by
  let _ := K.finite
  refine (finite_range (fun J : Set K.Index => sliceAt S p ∩ K.group J p)).subset ?_
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨J,h,_⟩ := K.component_group p x
  exact ⟨J,h.symm⟩

theorem component_iff (p : P) (x y : X) :
    y ∈ connectedComponentIn (sliceAt S p) x ↔
      x ∈ sliceAt S p ∧ y ∈ sliceAt S p ∧ ∀ J : Set K.Index,
        (∀ v ∈ sliceAt S p, v ∈ K.group J p → v ∉ K.group Jᶜ p) →
        x ∈ K.group J p → y ∈ K.group J p := by
  let A := sliceAt S p
  constructor
  · intro hy
    have hx : x ∈ A := connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩
    have hsub := connectedComponentIn_subset A x
    refine ⟨hx,hsub hy,fun J hsep hx' => ?_⟩
    by_contra h
    have hy' := (K.group_cover J p (hsub hy)).resolve_left h
    obtain ⟨v,hv,hl,hr⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn A x))
      _ _ (K.group_closed J p) (K.group_closed Jᶜ p) (hsub.trans (K.group_cover J p))
      ⟨x,mem_connectedComponentIn hx,hx'⟩ ⟨y,hy,hy'⟩
    exact hsep v (hsub hv) hl hr
  · rintro ⟨hx,hy,h⟩
    obtain ⟨J,he,hsep⟩ := K.component_group p x
    have hx' := mem_connectedComponentIn hx
    rw [he] at hx' ⊢
    exact ⟨hy,h J hsep hx'.2⟩

include K in
theorem relation (hs : Definable T S) :
    Definable T {z : P × X × X | z.2.2 ∈ connectedComponentIn (sliceAt S z.1) z.2.1} := by
  let _ := K.finite
  let a := DefMap.var (T := T) (X := P × X × X)
  let l := a.fst.pair a.snd.fst
  let r := a.fst.pair a.snd.snd
  simp only [K.component_iff, ofPred_and, ofPred_forall]
  refine (l.test hs).inter ((r.test hs).inter (.finite_iInter fun J => ?_))
  have hd := (hs.imp ((K.group_definable J).imp (K.group_definable Jᶜ).compl)).every
  exact (a.fst.test hd).imp ((l.test (K.group_definable J)).imp (r.test (K.group_definable J)))

end Pieces
end DulacOmin
