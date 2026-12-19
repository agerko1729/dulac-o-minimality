module

public import SharpLN.SheetMeasure
public import SharpLN.PlanarCost

@[expose] public section

/-!
# Planar images and two choices of projection parameter

The fixed partition defines the mass measure. A second partition
may use a different scaling in one coordinate. Charge its sheets
either to the mass of the source or to the fiber count for this
special coordinate.
-/

namespace SharpLN.Annular.Curve.Sheets

open Set Function Filter MeasureTheory PlanarCost
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X κ : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] {c : κ → X → ℂ} {P : κ → Set X}
  {σ τ : κ → ℝ} {δ q : ℝ} (p : Sheets c P σ δ) (hc : ∀ k, Continuous (c k))
  {g : X → Plane} {A : Set X}

omit [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [BorelSpace X] in
theorem cover_inter (A : Set X) : (⋃ j, p.dom j ∩ A) = A := by
  rw [← iUnion_inter, p.cover, univ_inter]

omit [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [BorelSpace X] in
theorem sum_mass (μ : Measure X) [IsFiniteMeasure μ] (hm : MeasurableSet A) :
    ∑ j, μ.real (p.dom j ∩ A) = μ.real A := by
  have hd : Pairwise (Disjoint on (fun j => p.dom j ∩ A)) :=
    fun _ _ h => (p.disjoint h).mono inter_subset_left inter_subset_left
  rw [← measureReal_iUnion_fintype hd (fun j => (p.measurable j).inter hm), p.cover_inter]

omit [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [BorelSpace X] in
theorem image_le_sum (g : X → Plane) (A : Set X) :
    volume.real (g '' A) ≤ ∑ j, volume.real (g '' (p.dom j ∩ A)) := by
  have h := measureReal_iUnion_fintype_le (μ := volume) (fun j => g '' (p.dom j ∩ A))
  rwa [← image_iUnion, p.cover_inter] at h

include hc in
theorem graph_le {L : ℝ} (hm : MeasurableSet A) (hL : 0 ≤ L)
    (h : ∀ j, ∀ x ∈ p.dom j ∩ A, ∀ y ∈ p.dom j ∩ A,
      dist (g x) (g y) ≤ L * dist (p.proj j x) (p.proj j y)) :
    volume.real (g '' A) ≤ 2 * L^2 * p.measure.real A := by
  rw [p.measure_cost hc hm, cost, Finset.mul_sum]
  exact (p.image_le_sum _ _).trans (Finset.sum_le_sum fun j _ =>
    graph hL (p.image_lt_top hc j _).ne (h j))

include hc in
theorem mixed (e : Sheets c P τ δ) (k : κ) {L M R : ℝ}
    (hm : MeasurableSet A) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hb : ∀ x ∈ A, ‖c k x‖ ≤ R)
    (hf : ∀ (w : ℂ) (S : Finset X), (∀ x ∈ S, x ∈ P k ∧ c k x = w) → (S.card : ℝ) ≤ q)
    (h : ∀ j, (∀ t, ∀ x ∈ p.dom t ∩ (e.dom j ∩ A), ∀ y ∈ p.dom t ∩ (e.dom j ∩ A),
      dist (g x) (g y) ≤ L * dist (p.proj t x) (p.proj t y)) ∨
      (e.key j = k ∧ ∀ x ∈ e.dom j ∩ A, ∀ y ∈ e.dom j ∩ A,
        dist (g x) (g y) ≤ M * dist (e.proj j x) (e.proj j y))) :
    volume.real (g '' A) ≤ 2 * L^2 * p.measure.real A + 2 * M^2 * (Real.pi * R^2 * q) := by
  classical
  have : IsFiniteMeasure p.measure := p.finite_measure hc
  let b (j : Fin e.n) := volume.real (e.proj j '' (e.dom j ∩ A))
  have hj (j : Fin e.n) : volume.real (g '' (e.dom j ∩ A)) ≤
      2 * L^2 * p.measure.real (e.dom j ∩ A) + 2 * M^2 * (if e.key j = k then b j else 0) := by
    rcases h j with hu | ⟨hk, hv⟩
    · exact (p.graph_le hc ((e.measurable j).inter hm) hL hu).trans
        (le_add_of_nonneg_right (by dsimp [b]; positivity))
    · rw [ite_eq_left hk]
      exact (graph hM (e.image_lt_top hc j _).ne hv).trans (le_add_of_nonneg_left (by positivity))
  have ht := (e.image_le_sum g A).trans (Finset.sum_le_sum fun j _ => hj j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e.sum_mass p.measure hm,
    ← Finset.sum_filter] at ht
  exact ht.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (e.by_key k hm (hc k) hR hb hf) (by positivity)) _)

end

end SharpLN.Annular.Curve.Sheets
