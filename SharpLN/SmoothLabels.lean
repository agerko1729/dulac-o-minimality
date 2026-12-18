module

public import SharpLN.OrdinaryInvariant
public import SharpLN.SmoothElimination

@[expose] public section

/-!
# Combining finitely many tangent labels

The cost recorded at a node concerns only the union
of its tangent pieces. Transverse pieces contribute
nothing to that cost.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

variable {σ ι : Type} {V : PolyField σ} {S : Set (σ → ℝ)} {D : ℕ}

theorem empty_budget : SignBudget id (∅ : Set (σ → ℝ)) D := by
  refine ⟨∅,by simp,by simp,by simp⟩

theorem budget_union [Fintype ι] {s : ι → Set (σ → ℝ)} (h : ∀ i, SignBudget id (s i) D) :
    SignBudget id (⋃ i, s i) (Fintype.card ι * D) := by
  classical
  have ha (t : Finset ι) : SignBudget id (⋃ i ∈ t, s i) (t.card * D) := by
    induction t using Finset.induction_on with
    | empty => simpa using (empty_budget (σ := σ) (D := 0))
    | @insert i t hi ih =>
      simpa [hi, Nat.add_mul, Nat.add_comm] using union_budget (h i) ih
  simpa using ha Finset.univ

def active (C : TangentCover V S) := {x | ∃ i, x ∈ C.piece i ∧ Tangent V (C.piece i) x}

def Labeled (V : PolyField σ) (S : Set (σ → ℝ)) (D : ℕ) : Prop :=
  ∃ C : TangentCover V S, SignBudget id (active C) D

theorem Labeled.mono {d : ℕ} (h : Labeled V S D) (hd : D ≤ d) : Labeled V S d :=
  Exists.imp (fun _ h' => budget_mono h' hd) h

theorem Labeled.tangent (hs : IsLocallyClosed S) (hD : SignBudget id S D)
    (ht : ∀ x ∈ S, Tangent V S x) : Labeled V S D := by
  let C : TangentCover V S := ⟨1,fun _ => S,fun _ => hs,fun _ h => ⟨0,h⟩,
    fun _ => Subset.rfl,fun _ _ _ _ => ht⟩
  have he : active C = S := by
    ext x
    exact ⟨fun ⟨_,hx,_⟩ => hx, fun hx => ⟨0,hx,ht _ hx⟩⟩
  exact ⟨C,he.symm ▸ hD⟩

theorem Labeled.transverse (hs : IsLocallyClosed S) (ht : ∀ x ∈ S, ¬Tangent V S x) : Labeled V S D := by
  let C : TangentCover V S := ⟨1,fun _ => S,fun _ => hs,fun _ h => ⟨0,h⟩,
    fun _ => Subset.rfl,fun _ x hx h => (ht x hx h).elim⟩
  have he : active C = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨_,hx,h⟩ => ht x hx h
  exact ⟨C,he.symm ▸ empty_budget⟩

theorem Labeled.combine [Fintype ι] (s : ι → Set (σ → ℝ)) (h : ∀ i, Labeled V (s i) D) :
    Labeled V (⋃ i, s i) (Fintype.card ι * D) := by
  classical
  choose C hC using h
  let A := Σ i, Fin (C i).count
  let e := Fintype.equivFin A
  let P (u : A) := (C u.1).piece u.2
  have hP (i) (j) : P (e.symm (e ⟨i,j⟩)) = (C i).piece j := by simp [P]
  let T : TangentCover V (⋃ i, s i) := {
    count := Fintype.card A
    piece := fun k => P (e.symm k)
    locClosed := fun _ => (C _).locClosed _
    cover := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := (C i).cover x hi
      exact ⟨e ⟨i,j⟩,by rw [hP]; exact hj⟩
    sub := fun _ => ((C _).sub _).trans (subset_iUnion s _)
    same := fun _ => (C _).same _
  }
  have he : active T = ⋃ i, active (C i) := by
    ext x
    constructor
    · rintro ⟨k,hk,ht⟩
      exact mem_iUnion_of_mem (e.symm k).1 ⟨(e.symm k).2,hk,ht⟩
    · intro hx
      obtain ⟨i,j,hj,ht⟩ := mem_iUnion.mp hx
      refine ⟨e ⟨i,j⟩, ?_⟩
      change x ∈ P (e.symm (e ⟨i,j⟩)) ∧ Tangent V (P (e.symm (e ⟨i,j⟩))) x
      rw [hP]
      exact ⟨hj,ht⟩
  exact ⟨T,he.symm ▸ budget_union hC⟩

theorem Labeled.union {T : Set (σ → ℝ)} (h : Labeled V S D) (h' : Labeled V T D) :
    Labeled V (S ∪ T) (2*D) := by
  let s : Bool → Set (σ → ℝ) := fun i => cond i S T
  have he : (⋃ i, s i) = S ∪ T := by ext; simp [s, or_comm]
  rw [← he]
  exact Labeled.combine s (fun i => by cases i <;> assumption)

end
end SharpLN.SmoothSA
