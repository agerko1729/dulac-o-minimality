module

public import SharpLN.HeightUnions
public import SharpLN.RankGraphs

@[expose] public section

/-!
# Individual wall costs on a regular connected base (§9.3)

Use pairwise tests to sort the union of heights, and
one-input tests to preserve every label. These labels
include the identity of the contributing inputs. Each
graph can thus be selected using one bounded input.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k N M F D : ℕ} {B : Set (RealSpace n)} {U V : ℕ → ℕ} {R : Blocks}

def baseLabel (B : Set (RealSpace n)) (Q : Set (RealSpace (n+1))) : Set (B × ℝ) :=
  {z | Fin.snoc z.1.val z.2 ∈ Q}

def onBase (B : Set (RealSpace n)) (Q : Set (RealSpace (n+1))) :=
  Fin.init ⁻¹' B ∩ Q

/-- The size of the array of walls may depend on the
number of inputs. The cost of each wall does not. -/
theorem ordered_walls (cov : CoverBounds (sources R) compress U V)
    (hB : IsConnected B) (W : Fin N → Set (RealSpace (n+1)))
    (Q : Set (Set (RealSpace (n+1)))) (hQ : ∀ i, W i ∈ Q)
    (hw : ∀ i, definableTable R (n+1) (onBase B (W i)) F D)
    (s : Fin N → B → Finset ℝ)
    (hs : ∀ i x, fiber (W i) x.val = (s i x : Set ℝ))
    (hsz : ∀ i x, (s i x).card ≤ M)
    (hb : ∀ x i, locallyBoundedHeight (s i) x)
    (hr : ∀ x i j, RegularHeight (pairHeights s i j) x)
    (hl : ∀ x i T, T ∈ Q → RegularHeight (labeled (s i) (baseLabel B T)) x ∧
      RegularHeight (labeled (s i) (baseLabel B T)ᶜ) x) :
    ∃ k ≤ N*M, ∃ f : Fin k → RealSpace n → ℝ,
      (∀ x ∈ B, StrictMono (fun i => f i x)) ∧ walls B f = ⋃ j, onBase B (W j) ∧
      (∀ i, SectionOn B (f i) ∧ definableTable R (n+1) (sectionGraph B (f i))
        (selectionFormat U F) ((D+2)^selectionExponent V F)) ∧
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
  have hd : Definable (walls B f) := by
    rw [ht]
    let H j := onBase B (W j)
    have hp : Depends (⋃ j, H j) (List.ofFn H) := by
      intro x y hxy
      simp only [mem_iUnion]
      exact exists_congr (fun j => hxy (H j) (List.mem_ofFn.mpr ⟨j,rfl⟩))
    exact hp.definable (fun _ h => by obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact (hw j).1)
  have hc (i) : SectionOn B (f i) := by
    refine ⟨continuousOn_iff_continuous_domRestrict.mpr ?_,wall_definable hd ho i⟩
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
  exact cov.wall (W := onBase B (W j)) hc ho i (fun _ hh => ⟨hh.1,hi hh⟩)
    (ht.symm ▸ subset_iUnion (fun i => onBase B (W i)) j) (hw j).2

end

end SharpLN.Presentation
