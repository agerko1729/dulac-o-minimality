module

public import SharpLN.ExceptionalCosts
public import SharpLN.HeightUnions
public import SharpLN.SharpWalls

@[expose] public section

/-!
# A finite family of regularity tests (§9.3)

The number of tests is quadratic in the number of
inputs and labels. Each test uses at most two input
predicates and has a cost independent of their number.
-/

namespace SharpLN.Presentation

open LN Filtration HeightTest Set

set_option autoImplicit false

noncomputable section

variable {n N F D : ℕ} {A : Assignment} {B : Set (RealSpace n)}
variable {ι : Type*} [Fintype ι]

def attachLabel (Q : Set (RealSpace (n+1))) (b : Bool) :=
  if b then Q else Qᶜ

def inputLabel (Q : Set (RealSpace (n+1))) : Set (RealSpace n × ℝ) :=
  {z | Fin.snoc z.1 z.2 ∈ Q}

def restrictFamily (B : Set (RealSpace n)) (s : Fin N → RealSpace n → Finset ℝ)
    (i : Fin N) (x : B) := s i x.val

abbrev TestIndex (N : ℕ) (ι : Type*) := Fin N ⊕ ((Fin N × Fin N) ⊕ (Fin N × ι × Bool))

def testSets (s : Fin N → RealSpace n → Finset ℝ) (Q : ι → Set (RealSpace (n+1))) :
    TestIndex N ι → Set (RealSpace n)
  | .inl i => {x | locallyBoundedHeight (s i) x}
  | .inr (.inl (i,j)) => {x | RegularHeight (pairHeights s i j) x}
  | .inr (.inr (i,j,b)) => {x | RegularHeight (labeled (s i) (inputLabel (attachLabel (Q j) b))) x}

variable {s : Fin N → RealSpace n → Finset ℝ} {Q : ι → Set (RealSpace (n+1))}

omit [Fintype ι] in
private theorem testShape (hs : ∀ i, Cost A (n+1) (heights (s i)) F D)
    (hq : ∀ j, Cost A (n+1) (Q j) F D) (p : TestIndex N ι) :
    ∃ w, Cost A (n+1) (heights w) F (2*D) ∧
      (testSets s Q p = {x | locallyBoundedHeight w x} ∨ testSets s Q p = {x | RegularHeight w x}) := by
  rcases p with i | ⟨i,j⟩ | ⟨i,j,b⟩
  · exact ⟨s i,(hs i).enlarge le_rfl (by omega),.inl rfl⟩
  · refine ⟨pairHeights s i j,?_,.inr rfl⟩
    have he : heights (pairHeights s i j) = heights (s i) ∪ heights (s j) := by
      ext; simp [heights,pairHeights]
    rw [he]
    exact ((hs i).union (hs j)).enlarge (by omega) (by omega)
  · let P := attachLabel (Q j) b
    refine ⟨labeled (s i) (inputLabel P),?_,.inr rfl⟩
    have he : heights (labeled (s i) (inputLabel P)) = heights (s i) ∩ P := by
      ext; simp [heights,inputLabel]
    rw [he]
    have hp : Cost A (n+1) P F D := by cases b; exact (hq j).compl; exact hq j
    exact ((hs i).inter hp).enlarge (by omega) (by omega)

theorem test_card : Fintype.card (TestIndex N ι) = N + (N*N+N*(Fintype.card ι*2)) := by simp [TestIndex]

omit [Fintype ι] in
theorem test_cost (hn : n+1 ≤ F) (hs : ∀ i, Cost A (n+1) (heights (s i)) F D)
    (hq : ∀ j, Cost A (n+1) (Q j) F D) (p : TestIndex N ι) :
    Cost A n (testSets s Q p) (F+4*n+12) (18*D+18*n+84) := by
  obtain ⟨w,hw,h | h⟩ := testShape hs hq p
  · rw [h]; exact (locallyBoundedHeight_cost hn hw).enlarge le_rfl (by omega)
  · rw [h]; exact (regularHeight_cost hn hw).enlarge le_rfl (by omega)

omit [Fintype ι] in
theorem test_dense (hn : n+1 ≤ F) (hs : ∀ i, Cost A (n+1) (heights (s i)) F D)
    (hq : ∀ j, Cost A (n+1) (Q j) F D)
    (hb : ∀ Y : Set (RealSpace n), Cost A n Y (F+4*n+12) (18*D+18*n+84) → Dense (frontier Y)ᶜ)
    (p : TestIndex N ι) : Dense (testSets s Q p) := by
  obtain ⟨w,hw,he⟩ := testShape hs hq p
  have hh := dense_of_base hn hw (fun Y hy => hb Y (hy.enlarge (by omega) (by omega)))
  rcases he with he | he
  · exact he.symm ▸ hh.2
  · exact he.symm ▸ hh.1

/-- The relative tests needed after restricting to a cell. -/
structure WallRegularity (B : Set (RealSpace n)) (s : Fin N → RealSpace n → Finset ℝ)
    (Q : ι → Set (RealSpace (n+1))) : Prop where
  bounded : ∀ x i, locallyBoundedHeight (restrictFamily B s i) x
  pairs : ∀ x i j, RegularHeight (pairHeights (restrictFamily B s) i j) x
  labels : ∀ x i T, T ∈ range Q → RegularHeight (labeled (restrictFamily B s i) (baseLabel B T)) x ∧
    RegularHeight (labeled (restrictFamily B s i) (baseLabel B T)ᶜ) x

omit [Fintype ι] in
theorem regularity_of_tests (ho : IsOpen B) (hd : ∀ p, Dense (testSets s Q p))
    (hc : ∀ p, B ⊆ testSets s Q p ∨ Disjoint B (testSets s Q p)) : WallRegularity B s Q := by
  have h (p) : B ⊆ testSets s Q p := open_compatible (hd p) ho (hc p)
  have hf : Continuous (Subtype.val : B → RealSpace n) := continuous_subtype_val
  constructor
  · intro x i
    obtain ⟨a,b,hh⟩ := h (.inl i) x.property
    exact ⟨a,b,(hf.tendsto x).eventually hh⟩
  · intro x i j
    exact RegularHeight.restrict hf (h (.inr (.inl (i,j))) x.property)
  · rintro x i T ⟨j,rfl⟩
    have hh (b : Bool) := RegularHeight.restrict hf (h (.inr (.inr (i,j,b))) x.property)
    constructor
    · exact hh true
    · exact hh false

end

end SharpLN.Presentation
