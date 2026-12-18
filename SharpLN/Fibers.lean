module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Data.Set.Card

/-!
# From almost every fiber to every fiber in Lemma 2.1

The bound here uses extended cardinality, so an infinite fiber can
never have size zero. No compactness or properness is required.
-/

public section

set_option autoImplicit false

namespace SharpLN

open Set MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- For an open map out of a Hausdorff space, any finite lower bound
on the size of a fiber persists on an open neighborhood. -/
theorem isOpen_fiber_ge {g : X → Y} (hg : IsOpenMap g) (n : ℕ) :
    IsOpen {y : Y | (n : ℕ∞) ≤ (g ⁻¹' {y}).encard} := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨x, hx, hinj⟩ := (le_encard_iff_exists_fin_injective _ n).mp hy
  obtain ⟨U, hU, hd⟩ := (finite_range x).t2_separation
  refine ⟨⋂ i : Fin n, g '' U (x i), ?_, isOpen_iInter_of_finite fun i => hg _ (hU _).2, ?_⟩
  · intro z hz
    have hex (i : Fin n) : ∃ u ∈ U (x i), g u = z := mem_iInter.mp hz i
    choose u hu he using hex
    refine (le_encard_iff_exists_fin_injective _ n).mpr ⟨u, he, ?_⟩
    intro i j hij
    by_contra hne
    have hdis := hd (mem_range_self i) (mem_range_self j) (hinj.ne hne)
    exact Set.disjoint_left.mp hdis (hu i) (hij.symm ▸ hu j)
  · exact mem_iInter.mpr fun i => ⟨x i, (hU _).1, hx i⟩

/-- A dense set of fibers is enough for an upper bound. -/
theorem fiber_le_of_dense {g : X → Y} (hg : IsOpenMap g) {N : ℕ}
    (h : Dense {y | (g ⁻¹' {y}).encard ≤ N}) (y : Y) :
    (g ⁻¹' {y}).encard ≤ N := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨z, hz, hzn⟩ := h.exists_mem_open (isOpen_fiber_ge hg n) ⟨y, hn⟩
  exact hzn.trans hz

/-- The final persistence step in Lemma 2.1. A local homeomorphism
suffices in place of a local diffeomorphism. -/
theorem fiber_le_of_ae [MeasurableSpace Y] (μ : Measure Y) [μ.IsOpenPosMeasure]
    {g : X → Y} (hg : IsLocalHomeomorph g) {N : ℕ}
    (h : ∀ᵐ y ∂μ, (g ⁻¹' {y}).encard ≤ N) (y : Y) :
    (g ⁻¹' {y}).Finite ∧ (g ⁻¹' {y}).ncard ≤ N :=
  encard_le_coe_iff_finite_ncard_le.mp (fiber_le_of_dense hg.isOpenMap (μ.dense_of_ae h) y)

end SharpLN
