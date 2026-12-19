module

public import SharpLN.SharpWalls

@[expose] public section

/-!
# Continuous walls in a general expansion

As in `PeriodWalls`, rank formulas witness expressibility of the
individual walls. Their uniform costs come from connected components of
a single contributing input. No containment in the LN language is used.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set HeightTest

variable {A L : Assignment} {E U : ℕ → ℕ} {n F D : ℕ} {X Y : Set (RealSpace n)}

theorem finite_union {ι : Type*} (s : Finset ι) (Z : ι → Set (RealSpace n))
    (hn : n ≤ F) (hz : ∀ i ∈ s, Cost A n (Z i) F D) :
    Cost A n (⋃ i ∈ s, Z i) F (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
    simpa [he] using ((Cost.poly (A := A) (0 : MvPolynomial (Fin n) ℝ)).compl.enlarge hn le_rfl)
  | @insert i s hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    simpa only [max_self] using (hz i (Finset.mem_insert_self i s)).union
      (ih (fun j hj => hz j (Finset.mem_insert_of_mem hj)))

structure Selection (A : Assignment) (H : ℕ → ℕ) : Prop where
  mono : Monotone H
  arity : ∀ n X F D, Cost A n X F D → n ≤ F
  unary : ∀ X (F D : ℕ), Cost A 1 X F D → b₀ X ≤ (↑((D + 2) ^ H F) : ℕ∞)
  select : ∀ n X Y F D, Cost A n X F D → ComponentSelection X Y →
    (∃ f d, Cost A n Y f d) → Cost A n Y (H F) ((D + 2) ^ H F)


variable {n k N M F D : ℕ} {B : Set (RealSpace n)} {A : Assignment} {H : ℕ → ℕ}
variable {W : Set (RealSpace (n+1))} {f : Fin k → RealSpace n → ℝ}

abbrev Expressible (A : Assignment) (X : Set (RealSpace n)) : Prop :=
  ∃ F D, Cost A n X F D

private theorem dropMin_expressible (ctrl : Selection A H) (h : Expressible A W) : Expressible A (dropMin W) := by
  obtain ⟨F,D,h⟩ := h
  let p : Fin (n+1) → Formula.Arg (n+1+1) :=
    Fin.snoc (fun i => .inl i.castSucc.castSucc) (.inl (Fin.last _))
  have hp (z) (t : ℝ) : Formula.args p (Fin.snoc z t) = Fin.snoc (Fin.init z) t := by
    refine funext (Fin.lastCases ?_ (fun i => ?_)) <;> simp [Formula.args, p, Fin.init]
  let i := Fin.last (n+1)
  let j := (Fin.last n).castSucc
  have he : dropMin W = W ∩ Formula.existsLast (less i j ∩ Formula.args p ⁻¹' W) := by
    ext y; simp [dropMin,Formula.existsLast,less,hp,i,j]
  rw [he]
  have hh := h.inter (Formula.existsLast_cost ((less_cost i j).inter
    (Formula.pullback h (ctrl.arity _ _ _ _ h) p)))
  exact ⟨_,_,hh⟩

private theorem rankTail_expressible (ctrl : Selection A H) (h : Expressible A W) (m : ℕ) : Expressible A (rankTail W m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact dropMin_expressible ctrl ih

private theorem wall_expressible (ctrl : Selection A H) (hw : Expressible A (walls B f))
    (h : ∀ x ∈ B, StrictMono (fun i => f i x)) (i : Fin k) :
    Expressible A (sectionGraph B (f i)) := by
  have he : sectionGraph B (f i) = rankTail (walls B f) i.val ∩
      (rankTail (walls B f) (i.val+1))ᶜ := by
    ext z
    simp only [mem_inter_iff, mem_compl_iff, mem_rankTail h]
    constructor
    · intro hi
      refine ⟨⟨i,le_rfl,hi⟩,?_⟩
      rintro ⟨j,hj,hj'⟩
      have he := (h _ hi.1).injective (hi.2.symm.trans hj'.2)
      omega
    · rintro ⟨⟨j,hj,hj'⟩,hh⟩
      have ht : ¬i.val+1 ≤ j.val := fun hv => hh ⟨j,hv,hj'⟩
      have he : j = i := Fin.ext (by omega)
      exact he ▸ hj'
  rw [he]
  obtain ⟨_,_,h₁⟩ := rankTail_expressible ctrl hw i.val
  obtain ⟨_,_,h₂⟩ := rankTail_expressible ctrl hw (i.val+1)
  exact ⟨_,_,h₁.inter h₂.compl⟩

/-- The size of the array of walls may depend on the
number of inputs. The cost of each wall does not. -/
theorem Selection.ordered_walls (ctrl : Selection A H) (hN : 0 < N)
    (hB : IsConnected B) (W : Fin N → Set (RealSpace (n+1)))
    (Q : Set (Set (RealSpace (n+1)))) (hQ : ∀ i, W i ∈ Q)
    (hw : ∀ i, Cost A (n+1) (onBase B (W i)) F D)
    (s : Fin N → B → Finset ℝ)
    (hs : ∀ i x, fiber (W i) x.val = (s i x : Set ℝ))
    (hsz : ∀ i x, (s i x).card ≤ M)
    (hb : ∀ x i, locallyBoundedHeight (s i) x)
    (hr : ∀ x i j, RegularHeight (pairHeights s i j) x)
    (hl : ∀ x i T, T ∈ Q → RegularHeight (labeled (s i) (baseLabel B T)) x ∧
      RegularHeight (labeled (s i) (baseLabel B T)ᶜ) x) :
    ∃ k ≤ N*M, ∃ f : Fin k → RealSpace n → ℝ,
      (∀ x ∈ B, StrictMono (fun i => f i x)) ∧ walls B f = ⋃ j, onBase B (W j) ∧
      (∀ i, ContinuousOn (f i) B ∧ Cost A (n+1) (sectionGraph B (f i))
        (H F) ((D+2)^H F)) ∧
      ∀ i T, T ∈ Q → sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T := by
  classical
  have : PreconnectedSpace B := Subtype.preconnectedSpace hB.2
  obtain ⟨a,ha⟩ := hB.1
  let x₀ : B := ⟨a,ha⟩
  have hu (x : B) := heightUnion_regular (hr x)
  have hh := regular_family hu (fun x => heightUnion_bounded (hb x))
  let k := (heightUnion s x₀).card
  have hk : k ≤ N*M := by simpa only [Fintype.card_fin] using heightUnion_card (fun i => hsz i x₀)
  obtain ⟨g,hg,hg'⟩ := hh.sections x₀
  let f (i : Fin k) (x : RealSpace n) := if h : x ∈ B then g i ⟨x,h⟩ else 0
  have he (i) (x : B) : f i x.val = g i x := by simp [f,x.property]
  have ho (x : RealSpace n) (hx : x ∈ B) : StrictMono (fun i => f i x) := by
    have he' (i) : f i x = g i ⟨x,hx⟩ := he i ⟨x,hx⟩
    simp_rw [he']
    exact (hg' _).1
  have hgt (i) (x : B) : g i x ∈ heightUnion s x := by
    change g i x ∈ (heightUnion s x : Set ℝ)
    rw [← (hg' x).2]
    exact mem_range_self i
  have hz (i) (z : RealSpace (n+1)) (h : z ∈ sectionGraph B (f i)) :
      z = Fin.snoc (Fin.init z) (g i ⟨Fin.init z,h.1⟩) := by
    rw [← he i ⟨Fin.init z,h.1⟩, ← h.2, Fin.snoc_init_self]
  have ht : walls B f = ⋃ j, onBase B (W j) := by
    ext z
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      let x : B := ⟨Fin.init z,hi.1⟩
      obtain ⟨j,hj⟩ := mem_heightUnion.mp (hgt i x)
      have hm : g i x ∈ fiber (W j) x.val := by rw [hs]; exact hj
      exact mem_iUnion_of_mem j ⟨hi.1,(hz i z hi).symm ▸ hm⟩
    · intro h
      obtain ⟨j,hj,hj'⟩ := mem_iUnion.mp h
      let x : B := ⟨Fin.init z,hj⟩
      have hm : z (Fin.last n) ∈ fiber (W j) x.val := by simpa [fiber,x] using hj'
      rw [hs] at hm
      have ht : z (Fin.last n) ∈ (heightUnion s x : Set ℝ) := mem_heightUnion.mpr ⟨j,hm⟩
      rw [← (hg' x).2] at ht
      obtain ⟨i,hi⟩ := ht
      exact mem_iUnion_of_mem i ⟨hj,((he i x).trans hi).symm⟩
  have hd : Expressible A (walls B f) := by
    rw [ht]
    have hn := ctrl.arity _ _ _ _ (hw ⟨0, hN⟩)
    have ht' := finite_union Finset.univ (fun j => onBase B (W j)) hn (fun j _ => hw j)
    exact ⟨F, N * D, by simpa using ht'⟩
  have hexp (i) := wall_expressible ctrl hd ho i
  have hc (i) : ContinuousOn (f i) B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have he' : B.domRestrict (f i) = g i := funext (he i)
    rw [he']
    exact hg i
  have hql (i) (T) (hT : T ∈ Q) :
      sectionGraph B (f i) ⊆ T ∨ Disjoint (sectionGraph B (f i)) T := by
    rcases section_label (Q := baseLabel B T) (hg i) (hgt i)
      (fun x => labeledUnion_regular (hu x) (fun j => (hl x j T hT).1))
      (fun x => labeledUnion_regular (hu x) (fun j => (hl x j T hT).2)) with h | h
    · exact .inl fun z hi => (hz i z hi).symm ▸ h ⟨Fin.init z,hi.1⟩
    · exact .inr (Set.disjoint_left.mpr fun z hi hm =>
        h ⟨Fin.init z,hi.1⟩ (by
          change Fin.snoc (Fin.init z) (g i ⟨Fin.init z,hi.1⟩) ∈ T
          rwa [← hz i z hi]))
  refine ⟨k,hk,f,ho,ht,fun i => ⟨hc i,?_⟩,hql⟩
  have ha' : Fin.snoc a (f i a) ∈ sectionGraph B (f i) := by simp [sectionGraph,ha]
  have hm : Fin.snoc a (f i a) ∈ walls B f := mem_iUnion_of_mem i ha'
  rw [ht] at hm
  obtain ⟨j,_,hj⟩ := mem_iUnion.mp hm
  have hi := (hql i _ (hQ j)).resolve_right (fun hn => Set.disjoint_left.mp hn ha' hj)
  apply ctrl.select _ _ _ _ _ (hw j) _ (hexp i)
  exact wall_selection hc (fun x hx => (ho x hx).injective) i
    (fun _ hh => ⟨hh.1, hi hh⟩)
    (ht.symm ▸ subset_iUnion (fun i => onBase B (W i)) j)

end SharpLN.Extension
