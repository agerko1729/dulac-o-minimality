module

public import SharpLN.CurveFibers
public import SharpLN.CurveSlope
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Disjointed

@[expose] public section

/-!
# Finite partitions into weighted projection graphs

The compact curve is covered by finitely many neighborhoods
with a regular pivot and small coordinate distortion. Assign
each point to the first such neighborhood containing it.
-/

namespace SharpLN.Annular

open Set Function Filter MeasureTheory Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

namespace Curve

variable {X κ : Type*} [MeasurableSpace X] (c : κ → X → ℂ) (P : κ → Set X)
  (σ : κ → ℝ) (δ : ℝ)

/-- A partition by measurable, injective projection graphs. -/
structure Sheets where
  n : ℕ
  key : Fin n → κ
  dom : Fin n → Set X
  measurable : ∀ j, MeasurableSet (dom j)
  cover : ⋃ j, dom j = univ
  disjoint : Pairwise (Disjoint on dom)
  regular : ∀ j, dom j ⊆ P (key j)
  injective : ∀ j, InjOn (c (key j)) (dom j)
  dist_le : ∀ j, ∀ x ∈ dom j, ∀ y ∈ dom j, ∀ k,
    σ k * dist (c k x) (c k y) ≤ δ * σ (key j) * dist (c (key j) x) (c (key j) y)

theorem sheets_of_local [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (h : ∀ x : X, ∃ k, ∃ U ∈ 𝓝 x, U ⊆ P k ∧ InjOn (c k) U ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ j, σ j * dist (c j y) (c j z) ≤ δ * σ k * dist (c k y) (c k z)) :
    Nonempty (Sheets c P σ δ) := by
  classical
  choose k U hU hP hInj hd using h
  obtain ⟨F, hF⟩ := finite_cover_nhds_interior hU
  let e := (Fintype.equivFin ↥F).symm
  let V j := interior (U (e j).val)
  have hV : ⋃ j, V j = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, hy, hx⟩ := mem_iUnion₂.mp (hF.symm ▸ mem_univ x)
    exact mem_iUnion_of_mem (e.symm ⟨y, hy⟩) (by simpa [V] using hx)
  let D := disjointed V
  have hsub j : D j ⊆ U (e j).val := (disjointed_subset V j).trans interior_subset
  refine ⟨⟨_, fun j => k (e j).val, D, ?_, iUnion_disjointed.trans hV, disjoint_disjointed V,
    fun j => (hsub j).trans (hP _), fun j => (hInj _).mono (hsub j),
    fun j x hx y hy => hd _ x (hsub j hx) y (hsub j hy)⟩⟩
  intro j
  rw [show D j = disjointed V j from rfl, disjointed_eq_inter_compl]
  exact isOpen_interior.measurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => isOpen_interior.measurableSet.compl)

end Curve

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι)

theorem Chain.weighted_sheets (hp : ∀ j ∈ A.euler, 0 < A.inner j) (hr : G.CurveRank T i)
    (σ : A.Coord → ℝ) (hσ : ∀ k, 0 < σ k) {δ : ℝ} (hδ : 1 < δ) :
    Nonempty (Curve.Sheets (G.coord T i) (G.pivotSet T i) σ δ) := by
  have : CompactSpace (G.piece T i) := isCompact_iff_compactSpace.mp (G.piece_compact T i hp)
  apply Curve.sheets_of_local
  intro x
  let c := fun (k : A.Coord) (y : V ι) => A.coords y k
  have hF := G.system_contDiffAt T 1 (G.piece_in T i x)
  have hc (k : A.Coord) := Product.coords_smooth k (G.piece_in T i x)
  have he : ∃ k, Curve.Pivot (G.system T) i (c k) x.val := by
    obtain ⟨j, hj⟩ := hr x.val x.property
    refine ⟨.inl j, ?_⟩
    change Curve.Pivot (G.system T) i (fun y => y j) x.val
    unfold Curve.Pivot
    rw [(hasFDerivAt_apply (𝕜 := ℂ) j x.val).fderiv]
    exact hj
  obtain ⟨k, U, hU, hP, hInj, hd⟩ := Curve.local_graph c σ x.property.2 hF hc he hσ hδ
  refine ⟨k, Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    fun y hy => hP _ hy, fun y hy z hz h => ?_, fun y hy z hz j => ?_⟩
  · exact Subtype.ext (hInj ⟨hy, y.property.2⟩ ⟨hz, z.property.2⟩ h)
  · exact hd _ ⟨hy, y.property.2⟩ _ ⟨hz, z.property.2⟩ j

end

end SharpLN.Annular
