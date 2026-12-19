module

public import SharpLN.CurveSheets
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

/-!
# Area with finite projection multiplicity

Use plane Lebesgue measure on the selected parameter of each
sheet. The sheets partition the source, so overlapping images
of one parameter can be charged to distinct points of a fiber.
-/

namespace SharpLN.Annular.Curve

open Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {X κ : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  {c : κ → X → ℂ} {P : κ → Set X} {σ : κ → ℝ} {δ q : ℝ}

private theorem disk_area {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.closedBall (0 : ℂ) R) = Real.pi * R^2 := by
  simp [Measure.real, hR, mul_comm]

open Classical in
private theorem overlap {α : Type*} (S : Finset α) (U : α → Set ℂ)
    (hm : ∀ j ∈ S, MeasurableSet (U j)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ j ∈ S, U j ⊆ Metric.closedBall 0 R)
    (hc : ∀ w, ((S.filter fun j => w ∈ U j).card : ℝ) ≤ q) :
    ∑ j ∈ S, volume.real (U j) ≤ Real.pi * R^2 * q := by
  let D := Metric.closedBall (0 : ℂ) R
  let ν := volume.restrict D
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (isCompact_closedBall 0 R).measure_lt_top.ne
  let f (j : α) := (U j).indicator (fun _ => (1 : ℝ))
  have he (j : α) (hj : j ∈ S) : (∫ w, f j w ∂ν) = volume.real (U j) := by
    rw [show f j = (U j).indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator_const _ (hm j hj),
      smul_eq_mul, mul_one, measureReal_restrict_apply (hm j hj), inter_eq_left.mpr (hs j hj)]
  have hi (j : α) (hj : j ∈ S) : Integrable (f j) ν :=
    (integrable_const _).indicator (hm j hj)
  have hle (w : ℂ) : (∑ j ∈ S, f j w) ≤ q := by
    simpa [f, Set.indicator_apply, ← Finset.sum_filter] using hc w
  have h := integral_mono (integrable_finsetSum _ hi) (integrable_const q) hle
  rw [integral_finsetSum _ hi, integral_const, smul_eq_mul] at h
  have hD : ν.real univ = Real.pi * R^2 := by
    simp only [ν, measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    exact disk_area hR
  rwa [Finset.sum_congr rfl he, hD] at h

/-- Bound for any finite family of disjoint regular sheets of
one projection, possibly further restricted by measurable sets. -/
theorem image_cost {α : Type*} (S : Finset α) (U : α → Set X) (g : X → ℂ)
    (hg : Continuous g) {R : ℝ} (hr : 0 ≤ R)
    (hm : ∀ j ∈ S, MeasurableSet (U j)) (hi : ∀ j ∈ S, InjOn g (U j))
    (hd : (↑S : Set α).PairwiseDisjoint U)
    (hb : ∀ j ∈ S, ∀ x ∈ U j, ‖g x‖ ≤ R)
    (hc : ∀ (w : ℂ) (A : Finset X),
      (∀ x ∈ A, (∃ j ∈ S, x ∈ U j) ∧ g x = w) → (A.card : ℝ) ≤ q) :
    ∑ j ∈ S, volume.real (g '' U j) ≤ Real.pi * R^2 * q := by
  classical
  apply overlap S (fun j => g '' U j)
    (fun j hj => (hm j hj).image_of_continuousOn_injOn hg.continuousOn (hi j hj)) hr
  · rintro j hj _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hb j hj x hx)
  intro w
  let H := S.filter fun j => w ∈ g '' U j
  have he (j : H) : ∃ x ∈ U j.val, g x = w := (Finset.mem_filter.mp j.property).2
  choose z hz hw using he
  have hz' : Injective z := by
    intro j k h
    apply Subtype.ext
    by_contra hn
    have hh := hd (Finset.mem_filter.mp j.property).1 (Finset.mem_filter.mp k.property).1 hn
    exact Set.disjoint_left.mp hh (hz j) (h.symm ▸ hz k)
  have h := hc w (Finset.univ.image z) (by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨j.val, (Finset.mem_filter.mp j.property).1, hz j⟩, hw j⟩)
  simpa only [Finset.card_image_of_injective _ hz', Finset.card_univ, Fintype.card_coe] using h

namespace Sheets

variable (p : Sheets c P σ δ) (hc : ∀ k, Continuous (c k))

def proj (j : Fin p.n) := c (p.key j)

def cost (A : Set X) : ℝ := ∑ j, volume.real (p.proj j '' (p.dom j ∩ A))

theorem by_key [DecidableEq κ] (k : κ) {A : Set X} (hA : MeasurableSet A)
    (hg : Continuous (c k)) {R : ℝ} (hr : 0 ≤ R) (hb : ∀ x ∈ A, ‖c k x‖ ≤ R)
    (hf : ∀ (w : ℂ) (S : Finset X), (∀ x ∈ S, x ∈ P k ∧ c k x = w) → (S.card : ℝ) ≤ q) :
    ∑ j ∈ Finset.univ.filter (fun j => p.key j = k),
      volume.real (p.proj j '' (p.dom j ∩ A)) ≤ Real.pi * R^2 * q := by
  classical
  let F := Finset.univ.filter fun j => p.key j = k
  have he (j : Fin p.n) (hj : j ∈ F) := (Finset.mem_filter.mp hj).2
  have h : ∑ j ∈ F, volume.real (p.proj j '' (p.dom j ∩ A)) =
      ∑ j ∈ F, volume.real (c k '' (p.dom j ∩ A)) :=
    Finset.sum_congr rfl fun j hj => by rw [proj, he j hj]
  rw [h]
  apply image_cost F (fun j => p.dom j ∩ A) (c k) hg hr
    (fun j _ => (p.measurable j).inter hA)
  · intro j hj
    rw [← he j hj]
    exact (p.injective j).mono inter_subset_left
  · intro j _ k _ hne
    exact (p.disjoint hne).mono inter_subset_left inter_subset_left
  · exact fun _ _ x hx => hb x hx.2
  intro w S hS
  apply hf w S
  intro x hx
  obtain ⟨⟨j, hj, h₁, _⟩, hw⟩ := hS x hx
  exact ⟨he j hj ▸ p.regular j h₁, hw⟩

end Sheets
end
end SharpLN.Annular.Curve
