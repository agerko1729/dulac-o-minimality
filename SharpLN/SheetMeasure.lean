module

public import SharpLN.SheetArea
public import SharpLN.CurveProjections
import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

/-!
# The finite area measure selected by a graph partition

Pull back Lebesgue measure under the measurable injection on
each sheet and sum. Its mass on any measurable set is the
sheet cost. Its total mass satisfies the required area budget
by the slice estimate, without choosing a metric on the curve.
-/

namespace SharpLN.Annular

open Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

namespace Curve.Sheets

variable {X κ : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {c : κ → X → ℂ} {P : κ → Set X} {σ : κ → ℝ} {δ q : ℝ}
  (p : Sheets c P σ δ)

def measure : Measure X :=
  ∑ j, Measure.map Subtype.val (Measure.comap ((p.dom j).domRestrict (p.proj j)) volume)

theorem measure_apply (hc : ∀ k, Continuous (c k)) {A : Set X} (hm : MeasurableSet A) :
    p.measure A = ∑ j, volume (p.proj j '' (p.dom j ∩ A)) := by
  rw [measure, Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have he : MeasurableEmbedding ((p.dom j).domRestrict (p.proj j)) :=
    ContinuousOn.measurableEmbedding (p.measurable j) (hc _).continuousOn (p.injective j)
  rw [Measure.map_apply measurable_subtype_coe hm, Measure.comap_apply _ he.injective
    (fun _ h => he.measurableSet_image.mpr h) _ (measurable_subtype_coe hm)]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨x.property, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hx, ha⟩, rfl⟩
    exact ⟨⟨x, hx⟩, ha, rfl⟩

omit [PolishSpace X] [BorelSpace X] in
theorem image_lt_top [CompactSpace X] (hc : ∀ k, Continuous (c k)) (j : Fin p.n) (A : Set X) :
    volume (p.proj j '' A) < ⊤ :=
  (measure_mono (image_mono (subset_univ _))).trans_lt (isCompact_univ.image (hc _)).measure_lt_top

theorem finite_measure [CompactSpace X] (hc : ∀ k, Continuous (c k)) : IsFiniteMeasure p.measure := by
  constructor
  rw [p.measure_apply hc MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun j _ => p.image_lt_top hc j _

theorem measure_cost [CompactSpace X] (hc : ∀ k, Continuous (c k)) {A : Set X} (hm : MeasurableSet A) :
    p.measure.real A = p.cost A := by
  rw [Measure.real, p.measure_apply hc hm, ENNReal.toReal_sum (fun j _ => (p.image_lt_top hc j _).ne)]
  rfl

theorem cost_bound [Fintype κ] (hc : ∀ k, Continuous (c k)) {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ k x, ‖c k x‖ ≤ R)
    (hf : ∀ (k : κ) (w : ℂ) (S : Finset X), (∀ x ∈ S, x ∈ P k ∧ c k x = w) → (S.card : ℝ) ≤ q) :
    p.cost univ ≤ Fintype.card κ * Real.pi * R^2 * q := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    p.by_key k MeasurableSet.univ (hc k) hr (fun x _ => hb k x) (hf k)
  rw [Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (p.key j))] at h
  simpa only [cost, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h

end Curve.Sheets

open AnnularRecursion

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {σ : A.Coord → ℝ} {δ q : ℝ}

theorem Chain.sheet_budget (hp : ∀ j ∈ A.euler, 0 < A.inner j) (hs : SliceBound G d q)
    (p : Curve.Sheets (G.coord T i) (G.pivotSet T i) σ δ) :
    p.cost univ ≤ areaBudget A B q := by
  have : CompactSpace (G.piece T i) := isCompact_iff_compactSpace.mp (G.piece_compact T i hp)
  have hm := margin_pos G.format_ge
  have h := p.cost_bound (G.coord_cont T i) (by linarith : 0 ≤ 1 + 6 * margin B)
    (fun k x => (A.coords_bound x.property.1 k).trans (by unfold heightRadius; linarith))
    (G.pivot_samples T i hs hp)
  simpa only [areaBudget, Product.Coord, Fintype.card_sum, Fintype.card_coe] using h

end
end SharpLN.Annular
