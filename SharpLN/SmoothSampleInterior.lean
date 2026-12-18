module

public import SharpLN.Fibers
public import Mathlib.Topology.LocallyClosed

@[expose] public section

/-!
# Moving finite samples into full pieces

A finite locally closed cover has dense union of relative
interiors. For a continuous open map one can move all
points of a finite fiber sample into this union at a
common new value.
-/

namespace SharpLN.SmoothSA

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem meet_interior (s : ι → Set X) (hs : ∀ i, IsLocallyClosed (s i)) (A : Finset ι)
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) (hU : ∀ x ∈ U, ∃ i ∈ A, x ∈ s i) :
    ∃ x ∈ U, ∃ i, x ∈ interior (s i) := by
  classical
  induction A using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    simpa using hU x hx
  | @insert i A _ ih =>
    by_cases h : U ⊆ closure (s i)
    · obtain ⟨V,W,hV,hW,he⟩ := hs i
      have h' : closure (s i) ⊆ W := closure_minimal (he.symm ▸ inter_subset_right) hW
      have hi : U ∩ V ⊆ s i := by rw [he]; exact fun _ hu => ⟨hu.2,h' (h hu.1)⟩
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp (h hx) U ho hx
      exact ⟨y,hy,i,interior_maximal hi (ho.inter hV) ⟨hy,(he ▸ hy').1⟩⟩
    · obtain ⟨x,hx,hx'⟩ := not_subset.mp h
      obtain ⟨y,hy,i,hi⟩ := ih (ho.sdiff isClosed_closure) (show (U \ closure (s i)).Nonempty from ⟨x,hx,hx'⟩)
        (fun y hy => by
          obtain ⟨j,hj,hj'⟩ := hU y hy.1
          have hne : j ≠ i := fun e => hy.2 (subset_closure (e ▸ hj'))
          exact ⟨j,(Finset.mem_insert.mp hj).resolve_left hne,hj'⟩)
      exact ⟨y,hy.1,i,hi⟩

theorem dense_interiors [Fintype ι] (s : ι → Set X) (hs : ∀ i, IsLocallyClosed (s i))
    (h : ∀ x, ∃ i, x ∈ s i) : Dense (⋃ i, interior (s i)) := by
  intro x
  refine mem_closure_iff.mpr fun U ho hx => ?_
  obtain ⟨y,hy,i,hi⟩ := meet_interior s hs Finset.univ ho ⟨x,hx⟩
    (fun z _ => (h z).imp fun i hi => ⟨Finset.mem_univ i,hi⟩)
  exact ⟨y,hy,mem_iUnion_of_mem i hi⟩

theorem open_common_value {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f)
    {S : Set X} (hs : IsOpen S) (hd : Dense S) (U : ι → Set X) (hu : ∀ i, IsOpen (U i))
    (A : Finset ι) {V : Set Y} (hv : IsOpen V) (hn : V.Nonempty) (hh : ∀ i ∈ A, V ⊆ f '' U i) :
    ∃ y ∈ V, ∀ i ∈ A, y ∈ f '' (U i ∩ S) := by
  classical
  induction A using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨y,hy⟩ := hn
    exact ⟨y,hy,by simp⟩
  | @insert i A _ ih =>
    obtain ⟨y,hy⟩ := hn
    obtain ⟨x,hx,hx'⟩ := hh i (Finset.mem_insert_self _ _) hy
    have hxV : (U i ∩ f ⁻¹' V).Nonempty := ⟨x,hx,show f x ∈ V from hx'.symm ▸ hy⟩
    obtain ⟨z,hz,hz',hz''⟩ := hd.exists_mem_open ((hu _).inter (hv.preimage hf)) hxV
    obtain ⟨w,hw,hw'⟩ := ih (hv.inter (ho _ ((hu i).inter hs))) ⟨f z,hz'',z,⟨hz',hz⟩,rfl⟩
      (fun j hj => inter_subset_left.trans (hh _ (Finset.mem_insert_of_mem hj)))
    exact ⟨w,hw.1,by simpa using And.intro hw.2 hw'⟩

theorem sample_interior [T2Space X] {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f)
    {S : Set X} (hs : IsOpen S) (hd : Dense S) {n : ℕ} {y : Y} (hn : (n : ℕ∞) ≤ (f ⁻¹' {y}).encard) :
    ∃ z, (n : ℕ∞) ≤ (S ∩ f ⁻¹' {z}).encard := by
  classical
  obtain ⟨x,hx,hinj⟩ := (le_encard_iff_exists_fin_injective _ n).mp hn
  obtain ⟨U,hU,hsep⟩ := (finite_range x).t2_separation
  let V := ⋂ i, f '' U (x i)
  have hv : IsOpen V := isOpen_iInter_of_finite fun i => ho _ (hU _).2
  have hy : y ∈ V := mem_iInter.mpr fun i => ⟨x i,(hU _).1,hx i⟩
  obtain ⟨z,_,hz⟩ := open_common_value hf ho hs hd (U ∘ x) (fun i => (hU _).2) Finset.univ hv ⟨y,hy⟩
    (fun i _ => iInter_subset _ i)
  choose w hw hw' using fun i => hz i (Finset.mem_univ i)
  refine ⟨z,(le_encard_iff_exists_fin_injective _ n).mpr ⟨w,fun i => ⟨(hw i).2,hw' i⟩,?_⟩⟩
  intro i j he
  by_contra hne
  have hdis := hsep (mem_range_self i) (mem_range_self j) (hinj.ne hne)
  exact Set.disjoint_left.mp hdis (hw i).1 (he.symm ▸ (hw j).1)

end
end SharpLN.SmoothSA
