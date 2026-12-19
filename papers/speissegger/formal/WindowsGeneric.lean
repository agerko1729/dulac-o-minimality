module
public import Speissegger.COne.Slices
public import Speissegger.FamilyQuestion
public import DulacOmin.Source
public import Mathlib.Topology.Baire.Lemmas

/-!
# Dense open sets for a whole family

Membership in a closed condition tested on a generically continuous
map is locally constant on a smaller dense open set. All interiors are
taken in the fibres so no exceptional parameter needs to be removed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.Windows
open Question FamilyQuestion

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- A single definable family of dense open sets witnesses the assertion. -/
def Generically (P : A → Plane → Prop) : Prop :=
  ∃ S : Set (A × Plane), Definable sourceAtoms S ∧
    ∀ a, IsOpen (fibre S a) ∧ Dense (fibre S a) ∧ ∀ z ∈ fibre S a, P a z

namespace Generically
variable {P Q : A → Plane → Prop}

theorem full (h : ∀ a z, P a z) : Generically P :=
  ⟨univ,DefMap.var.domain,fun a => ⟨isOpen_univ,dense_univ,fun z _ => h a z⟩⟩

theorem mono (h : Generically P) (h' : ∀ a z, P a z → Q a z) : Generically Q := by
  obtain ⟨S,hd,h⟩ := h
  exact ⟨S,hd,fun a => ⟨(h a).1,(h a).2.1,fun z hz => h' a z ((h a).2.2 z hz)⟩⟩

theorem and (h : Generically P) (k : Generically Q) :
    Generically (fun a z => P a z ∧ Q a z) := by
  obtain ⟨S,hs,h⟩ := h
  obtain ⟨T,ht,k⟩ := k
  refine ⟨S ∩ T, hs.inter ht,fun a => ?_⟩
  exact ⟨(h a).1.inter (k a).1, (h a).2.1.inter_of_isOpen_left (k a).2.1 (h a).1,
    fun z hz => ⟨(h a).2.2 z hz.1,(k a).2.2 z hz.2⟩⟩

theorem all {ι : Type} [Finite ι] {R : ι → A → Plane → Prop}
    (h : ∀ i, Generically (R i)) : Generically (fun a z => ∀ i, R i a z) := by
  choose S hd hs using h
  refine ⟨⋂ i, S i, Definable.finite_iInter hd,fun a => ?_⟩
  have he : fibre (⋂ i, S i) a = ⋂ i, fibre (S i) a := by ext; simp [fibre]
  rw [he]
  exact ⟨isOpen_iInter_of_finite fun i => (hs i a).1,
    dense_iInter_of_isOpen (fun i => (hs i a).1) (fun i => (hs i a).2.1),
    fun z hz i => (hs i a).2.2 z (mem_iInter.mp hz i)⟩

/-- The test is constant near each point of a dense open set in each fibre. -/
theorem branch {F : Type} [TopologicalSpace F] {f : A × Plane → F} {K : Set F}
    (hc : Generically (fun a z => ContinuousAt (fun y => f (a,y)) z))
    (hk : IsClosed K) (hd : Definable sourceAtoms (f ⁻¹' K)) :
    Generically (fun a z => (∀ᶠ y in 𝓝 z, f (a,y) ∈ K) ∨
                            (∀ᶠ y in 𝓝 z, f (a,y) ∉ K)) := by
  let T := f ⁻¹' K
  let S := {p : A × Plane | p.2 ∈ interior (fibre T p.1) ∪ interior (fibre T p.1)ᶜ}
  have hs : Definable sourceAtoms S :=
    (COne.interior_definable hd).union (COne.interior_definable hd.compl)
  obtain ⟨G,_,hg⟩ := hc
  refine ⟨S,hs,fun a => ⟨?_,?_,?_⟩⟩
  · change IsOpen (interior (fibre T a) ∪ interior (fibre T a)ᶜ)
    exact isOpen_interior.union isOpen_interior
  · refine dense_iff_inter_open.mpr fun V ho hv => ?_
    obtain ⟨z,hz⟩ := (hg a).2.1.inter_open_nonempty V ho hv
    by_cases h : V ∩ fibre G a ⊆ fibre T a
    · exact ⟨z,hz.1,Or.inl (interior_maximal h (ho.inter (hg a).1) hz)⟩
    obtain ⟨x,hx,h'⟩ := not_subset.mp h
    exact ⟨x,hx.1,Or.inr (mem_interior_iff_mem_nhds.mpr
      ((hg a).2.2 x hx.2 (hk.isOpen_compl.mem_nhds h')))⟩
  · rintro z (hz | hz)
    · exact Or.inl (mem_interior_iff_mem_nhds.mp hz)
    · exact Or.inr (mem_interior_iff_mem_nhds.mp hz)

end Generically
end Speissegger.Windows
