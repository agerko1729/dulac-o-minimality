module

public import SharpLN.Primitive
public import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

/-!
# Continuous sections over a connected base (§9.3)

A locally bounded closed family of finite fibers
is upper semicontinuous. Where each point of the relation is
locally on a single continuous graph, the fiber cardinality
is locally constant. Sorting the heights in each fiber then
produces continuous global sections. For real heights this
argument does not need simple connectivity of the base.
-/

namespace SharpLN.Presentation

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {X : Type*} [TopologicalSpace X] {s : X → Finset ℝ}

def heightRelation (s : X → Finset ℝ) : Set (X × ℝ) := {z | z.2 ∈ s z.1}

/-- Local continuous graphs in the relative topology of the
base, with locally bounded heights and no missing points. -/
structure HeightFamily (s : X → Finset ℝ) : Prop where
  closed : IsClosed (heightRelation s)
  bounded : ∀ x, ∃ a b : ℝ, ∀ᶠ y in 𝓝 x, (s y : Set ℝ) ⊆ Icc a b
  graphs : ∀ x t, t ∈ s x → ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ∃ f : X → ℝ,
    f x = t ∧ ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, ∀ u ∈ V, u ∈ s y ↔ u = f y

namespace HeightFamily

theorem upper (hs : HeightFamily s) (x : X) {V : Set ℝ} (hV : IsOpen V) (hx : (s x : Set ℝ) ⊆ V) :
    ∀ᶠ y in 𝓝 x, (s y : Set ℝ) ⊆ V := by
  obtain ⟨a,b,hbound⟩ := hs.bounded x
  have hb : {x} ×ˢ (Icc a b \ V) ⊆ (heightRelation s)ᶜ := by
    rintro ⟨y,t⟩ ⟨hy, _, ht⟩ he
    have he' : y = x := mem_singleton_iff.mp hy
    subst y
    exact ht (hx he)
  obtain ⟨A, B, ha, hb, hx', hb', hsub⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.diff hV) hs.closed.isOpen_compl hb
  filter_upwards [ha.mem_nhds (hx' (mem_singleton _)), hbound] with y hy hbt t ht
  by_contra hn
  exact hsub (a := (y,t)) ⟨hy, hb' ⟨hbt ht, hn⟩⟩ ht

/-- Label the local sheets by their increasing heights at the
center. This same order persists near the center. -/
theorem local_order (hs : HeightFamily s) (x : X) {k : ℕ} (hk : (s x).card = k) :
    ∃ f : Fin k → X → ℝ, (∀ i, ContinuousAt (f i) x) ∧
      ∀ᶠ y in 𝓝 x, StrictMono (fun i => f i y) ∧ range (fun i => f i y) = (s y : Set ℝ) := by
  classical
  let a := (s x).orderEmbOfFin hk
  choose V hV hmem f he hf ht using fun i =>
    hs.graphs x (a i) ((s x).orderEmbOfFin_mem hk i)
  refine ⟨f, hf, ?_⟩
  have hv : (s x : Set ℝ) ⊆ ⋃ i, V i := by
    rw [← (s x).range_orderEmbOfFin hk]
    rintro _ ⟨i, rfl⟩
    exact mem_iUnion_of_mem _ (hmem i)
  have hstay : ∀ᶠ y in 𝓝 x, ∀ i, f i y ∈ V i :=
    eventually_all.mpr fun i => (hf i).eventually ((hV i).mem_nhds ((he i).symm ▸ hmem i))
  have hlabel := eventually_all.mpr ht
  have horder : ∀ᶠ y in 𝓝 x, ∀ i j, i < j → f i y < f j y := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have h := (hf i).eventually_lt (hf j) (by rw [he, he]; exact a.strictMono hij)
      exact h.mono fun _ hh _ => hh
    · exact Eventually.of_forall fun _ hh => (hij hh).elim
  filter_upwards [hs.upper x (isOpen_iUnion hV) hv, hstay, hlabel, horder] with y hy hy' hy'' hy'''
  refine ⟨fun i j hh => hy''' i j hh, Set.ext fun t => ?_⟩
  constructor
  · rintro ⟨i, rfl⟩
    exact (hy'' i _ (hy' i)).mpr rfl
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hy ht)
    exact ⟨i, ((hy'' i _ hi).mp ht).symm⟩

theorem card_continuous (hs : HeightFamily s) : Continuous (fun x => (s x).card) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨f, _, hf⟩ := hs.local_order x rfl
  have he : ∀ᶠ y in 𝓝 x, (s y).card = (s x).card := by
    filter_upwards [hf] with y hy
    have h := congrArg Set.ncard hy.2
    simpa [Set.ncard_range_of_injective hy.1.injective] using h.symm
  exact continuousAt_const.congr_of_eventuallyEq he

/-- Global continuous enumeration of all heights in increasing order. -/
theorem sections [PreconnectedSpace X] (hs : HeightFamily s) (x₀ : X) :
    ∃ f : Fin (s x₀).card → X → ℝ, (∀ i, Continuous (f i)) ∧
      ∀ x, StrictMono (fun i => f i x) ∧ range (fun i => f i x) = (s x : Set ℝ) := by
  have hc (x : X) : (s x).card = (s x₀).card :=
    isPreconnected_univ.constant hs.card_continuous.continuousOn (mem_univ x) (mem_univ x₀)
  let f i x := (s x).orderEmbOfFin (hc x) i
  refine ⟨f, fun i => continuous_iff_continuousAt.mpr (fun x => ?_), fun x =>
    ⟨((s x).orderEmbOfFin (hc x)).strictMono, (s x).range_orderEmbOfFin (hc x)⟩⟩
  obtain ⟨g, hg, he⟩ := hs.local_order x (hc x)
  apply (hg i).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  have hr (j) : g j y ∈ s y := by
    change g j y ∈ (s y : Set ℝ)
    rw [← hy.2]
    exact ⟨j, rfl⟩
  exact (congrFun (Finset.orderEmbOfFin_unique (hc y) hr hy.1) i).symm

private def sheet {X : Type*} (f : X → ℝ) : Set (X × ℝ) := {z | z.2 = f z.1}

private theorem sheet_closed {f : X → ℝ} (h : Continuous f) : IsClosed (sheet f) :=
  isClosed_eq continuous_snd (h.comp continuous_fst)

private theorem sheet_connected [PreconnectedSpace X] {f : X → ℝ} (h : Continuous f) :
    IsPreconnected (sheet f) := by
  have he : sheet f = (fun x => (x, f x)) '' univ := by
    ext z
    constructor
    · intro hz
      exact ⟨z.1, mem_univ _, Prod.ext rfl hz.symm⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  rw [he]
  exact isPreconnected_univ.image _ (continuous_id.prodMk h).continuousOn

/-- Over a connected base every sorted graph is exactly one
connected component of the height relation. -/
theorem section_component [PreconnectedSpace X] {k : ℕ} (f : Fin k → X → ℝ)
    (hf : ∀ i, Continuous (f i))
    (hr : ∀ x, StrictMono (fun i => f i x) ∧ range (fun i => f i x) = (s x : Set ℝ))
    (i : Fin k) (x : X) :
    connectedComponentIn (heightRelation s) (x, f i x) = {z | z.2 = f i z.1} := by
  let W := heightRelation s
  let C := connectedComponentIn W (x, f i x)
  let S := sheet (f i)
  let T := ⋃ j : {j // j ≠ i}, sheet (f j)
  have hu : S ⊆ W := by
    intro z hz
    change z.2 ∈ (s z.1 : Set ℝ)
    rw [← (hr z.1).2]
    exact ⟨i, hz.symm⟩
  have ht : W ⊆ S ∪ T := by
    intro z hz
    have hv : z.2 ∈ (s z.1 : Set ℝ) := hz
    rw [← (hr z.1).2] at hv
    obtain ⟨j,hj⟩ := hv
    by_cases he : j = i
    · subst j
      exact .inl hj.symm
    · exact .inr (mem_iUnion_of_mem (⟨j, he⟩ : {j // j ≠ i}) hj.symm)
  have hd : Disjoint S T := by
    refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
    obtain ⟨j,hj⟩ := mem_iUnion.mp h₂
    exact j.property ((hr z.1).1.injective (hj.symm.trans h₁))
  have hx : (x, f i x) ∈ S := rfl
  have hs : S ⊆ C := (sheet_connected (hf i)).subset_connectedComponentIn hx hu
  refine Subset.antisymm ?_ hs
  intro y hy
  rcases ht (connectedComponentIn_subset _ _ hy) with h | h
  · exact h
  · obtain ⟨z, _, hz,hz'⟩ := isPreconnected_closed_iff.mp
      (show IsPreconnected C from isPreconnected_connectedComponentIn)
      S T (sheet_closed (hf i)) (isClosed_iUnion_of_finite fun j => sheet_closed (hf j))
      ((connectedComponentIn_subset _ _).trans ht) ⟨_, hs hx, hx⟩ ⟨_, hy, h⟩
    exact (Set.disjoint_left.mp hd hz hz').elim

/-- The number of sheets is exactly the number of components,
including when there are no sheets. -/
theorem section_count [PreconnectedSpace X] (hs : HeightFamily s) (x : X) :
    ENat.card (ConnectedComponents (heightRelation s)) = (s x).card := by
  obtain ⟨f,hf,hr⟩ := hs.sections x
  have hz (i) : (x, f i x) ∈ heightRelation s := by
    change f i x ∈ (s x : Set ℝ)
    rw [← (hr x).2]
    exact mem_range_self i
  let z i : heightRelation s := ⟨(x, f i x), hz i⟩
  let a i := ConnectedComponents.mk (z i)
  have he (i) (y : heightRelation s) : ConnectedComponents.mk y = a i ↔ y.val.2 = f i y.val.1 := by
    have hup := section_component f hf hr i x
    rw [connectedComponentIn_eq_image (hz i)] at hup
    have hh := Set.ext_iff.mp hup y.val
    constructor
    · intro h
      exact hh.mp ⟨y, ConnectedComponents.coe_eq_coe'.mp h, rfl⟩
    · intro h
      obtain ⟨u, hu, he⟩ := hh.mpr h
      exact (Subtype.ext he : u = y) ▸ ConnectedComponents.coe_eq_coe'.mpr hu
  have hin : Function.Injective a := fun i j hh => (hr x).1.injective ((he j (z i)).mp hh)
  have hsu : Function.Surjective a := by
    intro v
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe v
    have hy : y.val.2 ∈ (s y.val.1 : Set ℝ) := y.property
    rw [← (hr y.val.1).2] at hy
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, ((he i y).mpr hi.symm).symm⟩
  simpa using (ENat.card_congr (Equiv.ofBijective a ⟨hin, hsu⟩)).symm

end HeightFamily

end

end SharpLN.Presentation
