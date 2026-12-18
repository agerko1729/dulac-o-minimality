module
public import BoundQuestion
public import GlobalFamilyQuestion
public import Speissegger.Coordinates
public import Speissegger.FamilyAnswer.Language
public import DulacOmin.Selection

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Bounds
open Question FamilyQuestion
set_option autoImplicit false

open DulacOmin
open CycleQuestion (Orbit LimitCycle sectionImage IsolatedFixed)
open GlobalSections (Transversal Report)

private theorem isolated_one {S : Set ℝ} {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ S → z = x) (he : connectedComponentIn S x = connectedComponentIn S y) :
    x = y := by
  by_contra hn
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hi
  have hcover : connectedComponentIn S x ⊆ U ∪ {x}ᶜ := by
    intro z _
    rcases eq_or_ne z x with rfl | hz
    · exact .inl hu
    exact .inr hz
  obtain ⟨z,hc,hz,hn'⟩ := isPreconnected_connectedComponentIn _ _ ho isOpen_compl_singleton hcover
    ⟨x,mem_connectedComponentIn hx,hu⟩ ⟨y,he.symm ▸ mem_connectedComponentIn hy,Ne.symm hn⟩
  exact hn' (hU hz (connectedComponentIn_subset S x hc))

private theorem coord_inj {X : Plane → Plane} {S : Set Plane} (h : Transversal X S) :
    InjOn Prod.fst S := by
  obtain ⟨I,f,_,_,_,_,rfl,_⟩ := h
  rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩ (he : u = v)
  rw [he]

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : A × E → E} {D : Set (A × E)} {M : Set E}
    {U : Set (ℝ → ℝ)} {φ : Plane → E} {X : A → Plane → Plane} {W : Set (A × Plane)}

def Unique (V : A × E → E) (D : Set (A × E)) (M : Set E) :=
  ∀ a C C', Orbit (M ∩ fibre D a) (fun z => V (a,z)) C →
    Orbit (M ∩ fibre D a) (fun z => V (a,z)) C' → (C ∩ C').Nonempty → C = C'

private def marked (V : A × E → E) (D : Set (A × E)) (M : Set E)
    (φ : Plane → E) (W : Set (A × Plane)) (a : A) :=
  {C ∈ isolated V D M a | (C ∩ sectionImage φ W a).Nonempty}

/-- At each transversal, inject the marked cycles into the components
    of the fixed-point set in the scalar coordinate. -/
private theorem bound_one (hL : Interprets sourceAtoms (expanded U)) (hu : Unique V D M)
    (h : Report (expanded U) V D M φ X W) :
    ∃ N : ℕ, ∀ a, (marked V D M φ W a).encard ≤ N := by
  classical
  let R := (univ : Set ((ℝ × A) × E))
  let G := LocalCycles.graph (D.indicator V) M M φ W R
  obtain ⟨hG,_,_,hfix⟩ := h.2.2.2 ℝ R (names Definable.full).given
  let F := {w : A × ℝ | ((0,w.1),w.2,w.2) ∈ G}
  let p := DefMap.var (T := sourceAtoms) (X := A × ℝ)
  have hd : Definable sourceAtoms F :=
    (((DefMap.const (0:ℝ)).pair p.fst).pair (p.snd.pair p.snd)).test (hG.given.definable hL)
  obtain ⟨N,hN⟩ := family_bound source_tests hd
  refine ⟨N,fun a => ?_⟩
  let S := marked V D M φ W a
  have hit (C : Set E) (hC : C ∈ S) : ∃ x ∈ fibre W a, φ x ∈ C := by
    obtain ⟨_,hz,x,hx,rfl⟩ := hC.2
    exact ⟨x,hx,hz⟩
  let pick := fun C : Set E => if hC : C ∈ S then (hit C hC).choose else (0:Plane)
  have hp (C : Set E) (hC : C ∈ S) : pick C ∈ fibre W a ∧ φ (pick C) ∈ C := by
    simp only [pick,dite_eq_left hC]
    exact (hit C hC).choose_spec
  have hf (C : Set E) (hC : C ∈ S) : IsolatedFixed G (0,a) (pick C).1 := by
    have hopen : LocalCycles.OpenOn (M ∩ fibre D a) (fibre R (0,a)) := ⟨univ,isOpen_univ,rfl⟩
    exact (hfix 0 a hopen _).mpr ⟨pick C,(hp C hC).1,rfl,C,hC.1,subset_univ _,(hp C hC).2⟩
  let k := connectedComponentIn (fibre F a)
  let j := fun C : Set E => k (pick C).1
  have hm : MapsTo j S (k '' fibre F a) := fun C hC => ⟨_,(hf C hC).1,rfl⟩
  have hj : InjOn j S := by
    intro C hC C' hC' he
    have hh := isolated_one (S := fibre F a) (hf C hC).1 (hf C' hC').1 (hf C hC).2 he
    have eq := coord_inj (h.2.1 a).1 (hp C hC).1 (hp C' hC').1 hh
    exact hu a _ _ hC.1.1 hC'.1.1 ⟨φ (pick C),(hp C hC).2,eq.symm ▸ (hp C' hC').2⟩
  exact (encard_le_encard_of_injOn hm hj).trans (hN a)

/-- A cycle can meet several sections. Sum the individual bounds. -/
theorem sum_bound (hL : Interprets sourceAtoms (expanded U)) (hu : Unique V D M)
    {m : ℕ} (φ : Fin m → Plane → E) (X : Fin m → A → Plane → Plane)
    (W : Fin m → Set (A × Plane)) (h : ∀ i, Report (expanded U) V D M (φ i) (X i) (W i))
    (hs : ∀ a C, Orbit (M ∩ fibre D a) (fun z => V (a,z)) C →
       ∃ i, (C ∩ sectionImage (φ i) (W i) a).Nonempty) :
    Bounded V D M := by
  classical
  choose N hN using fun i => bound_one hL hu (h i)
  refine ⟨∑ i, N i,fun a => ?_⟩
  let S := fun i => marked V D M (φ i) (W i) a
  have hc : isolated V D M a ⊆ ⋃ i, S i := by
    intro C hC
    obtain ⟨i,hi⟩ := hs a C hC.1
    exact mem_iUnion_of_mem i ⟨hC,hi⟩
  apply (encard_mono hc).trans
  have hb (s : Finset (Fin m)) : (⋃ i ∈ s, S i).encard ≤ (∑ i ∈ s, N i : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.set_biUnion_insert,Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hN i a) ih)
  simpa using hb Finset.univ

end Speissegger.Bounds
