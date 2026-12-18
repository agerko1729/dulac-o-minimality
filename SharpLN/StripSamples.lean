module

public import SharpLN.Lateral
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Sampling near cuts

This is the metric and topological step of §4.3. A ball missing both
cuts would contain too much area. Short components that meet the inner
box are compact. An open phase map on a compact component reaches a
fixed phase, where the slice bound controls the number of samples.

The curve monotonicity, diameter and transversality estimates are inputs.
The proof does not require a point near a cut to lie on the same sheet.
-/

@[expose] public section

noncomputable section

namespace SharpLN.Strips

open MeasureTheory Set Metric

set_option autoImplicit false

variable {X Y ι : Type*} [MetricSpace X]

/-- The box in the lateral coordinates, possibly including reciprocal
coordinates of the same annuli. -/
def inBox (ξ : X → ι → ℂ) (r : ℝ) (x : X) : Prop := ∀ i, ‖ξ x i‖ ≤ r

/-- A component of a cut that cannot meet the boundary of the ambient
open set is compact. Only local closedness on the bounded ball is used. -/
theorem component_compact [ProperSpace X] {C : Set X} {x : X} {L : ℝ}
    (hx : x ∈ C) (hclosed : IsClosed (C ∩ closedBall x L))
    (hdiam : ∀ y ∈ connectedComponentIn C x, dist x y ≤ L) :
    IsCompact (connectedComponentIn C x) := by
  have hball : connectedComponentIn C x ⊆ closedBall x L :=
    fun y hy => mem_closedBall.mpr (by rw [dist_comm]; exact hdiam y hy)
  have hsub : closure (connectedComponentIn C x) ⊆ C ∩ closedBall x L :=
    closure_minimal (subset_inter (connectedComponentIn_subset _ _) hball) hclosed
  have hcc : closure (connectedComponentIn C x) ⊆ connectedComponentIn C x :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (hsub.trans inter_subset_left)
  exact (isCompact_closedBall x L).of_isClosed_subset
    (isClosed_of_closure_subset hcc) hball

/-- A compact component reaches every phase if the phase map is
continuous and open on a locally connected cut. -/
theorem component_covers [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {C : Set X} [LocallyConnectedSpace C] {x : X} (hx : x ∈ C)
    (hc : IsCompact (connectedComponentIn C x)) (p : X → Y)
    (hp : ContinuousOn p C) (ho : IsOpenMap (fun y : C => p y)) :
    p '' connectedComponentIn C x = univ := by
  have hclosed := (hc.image_of_continuousOn (hp.mono (connectedComponentIn_subset C x))).isClosed
  have hopen : IsOpen (p '' connectedComponentIn C x) := by
    rw [connectedComponentIn_eq_image hx, image_image]
    exact ho _ isOpen_connectedComponent
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨p x, x, mem_connectedComponentIn hx, rfl⟩

variable {ξ : X → ι → ℂ} {b ε q L : ℝ}

/-- Any interior point in the prescribed box is near a cut when a
ball missing the cuts would already exceed the whole area budget. -/
theorem near_cuts [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S C : Set X} (hε : 0 < ε) (harea : μ.real S ≤ 2 * ε)
    (hball : ∀ x ∈ S, inBox ξ (1 + 4 * b) x →
      Disjoint (ball x (2 * Real.sqrt ε)) C →
      Real.pi * (2 * Real.sqrt ε)^2 ≤ μ.real (S ∩ ball x (2 * Real.sqrt ε))) :
    ∀ x ∈ S ∪ C, inBox ξ (1 + 4 * b) x → ∃ y ∈ C, dist x y < 2 * Real.sqrt ε := by
  intro x hx hξ
  rcases hx with hx | hx
  · by_contra! hn
    have hd : Disjoint (ball x (2 * Real.sqrt ε)) C :=
      disjoint_left.mpr fun y hy hc => not_le_of_gt (by simpa [dist_comm] using hy) (hn y hc)
    have hle := (hball x hx hξ hd).trans ((measureReal_mono inter_subset_left).trans harea)
    rw [mul_pow, Real.sq_sqrt hε.le] at hle
    nlinarith only [hle, mul_lt_mul_of_pos_right Real.pi_gt_three hε, hε]
  · exact ⟨x, hx, by rw [dist_self]; positivity⟩

variable [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]

/-- The hypotheses on a single cut. Its phase map is open and continuous.
Only components meeting the specified box need a diameter estimate and
closedness within the diameter ball. -/
structure CutControl (C : Set X) (p : X → Y) (y₀ : Y)
    (ξ : X → ι → ℂ) (b L q : ℝ) : Prop where
  locallyConnected : LocallyConnectedSpace C
  continuous : ContinuousOn p C
  openPhase : IsOpenMap (fun y : C => p y)
  closed : ∀ x ∈ C, inBox ξ (1 + 5 * b) x → IsClosed (C ∩ closedBall x L)
  diameter : ∀ x ∈ C, inBox ξ (1 + 5 * b) x →
    ∀ y ∈ connectedComponentIn C x, dist x y ≤ L
  finite : (C ∩ p ⁻¹' {y₀}).Finite
  count : ((C ∩ p ⁻¹' {y₀}).ncard : ℝ) ≤ q

variable {p : X → Y} {y₀ : Y} [ProperSpace X]

theorem CutControl.near_mark {C : Set X} (hc : CutControl C p y₀ ξ b L q)
    {x : X} (hx : x ∈ C) (hbox : inBox ξ (1 + 5 * b) x) :
    ∃ y ∈ C ∩ p ⁻¹' {y₀}, dist x y ≤ L := by
  let _ := hc.locallyConnected
  have hd := hc.diameter x hx hbox
  have hk := component_compact hx (hc.closed x hx hbox) hd
  have hp : y₀ ∈ p '' connectedComponentIn C x := by
    rw [component_covers hx hk p hc.continuous hc.openPhase]
    exact mem_univ _
  obtain ⟨y, hy, he⟩ := hp
  exact ⟨y, ⟨connectedComponentIn_subset _ _ hy, he⟩, hd y hy⟩

/-- The samples can be taken from the union of the two phase fibers.
Their number is controlled by two slice bounds, even if a component
wraps around the circle many times. -/
theorem cut_samples {S C D : Set X} {δ : ℝ} (hδ : δ ≤ b)
    (hcoord : ∀ x y i, ‖ξ x i - ξ y i‖ ≤ dist x y)
    (hC : CutControl C p y₀ ξ b L q) (hD : CutControl D p y₀ ξ b L q)
    (hnear : ∀ x ∈ S, inBox ξ (1 + 4 * b) x → ∃ y ∈ C ∪ D, dist x y < δ) :
    ∃ n : ℕ, (n : ℝ) ≤ 2 * q ∧ ∃ sample : Fin n → X,
      (∀ j, sample j ∈ (C ∪ D) ∩ p ⁻¹' {y₀}) ∧
      ∀ x ∈ S, inBox ξ (1 + 4 * b) x → ∃ j, dist x (sample j) ≤ δ + L := by
  classical
  let F := (C ∩ p ⁻¹' {y₀}) ∪ (D ∩ p ⁻¹' {y₀})
  have hfin : F.Finite := hC.finite.union hD.finite
  let _ := hfin.fintype
  have hn : (Fintype.card F : ℝ) ≤ 2 * q := by
    rw [Set.fintypeCard_eq_ncard]
    have hh := Set.ncard_union_le (C ∩ p ⁻¹' {y₀}) (D ∩ p ⁻¹' {y₀})
    have hh' : (F.ncard : ℝ) ≤ (C ∩ p ⁻¹' {y₀}).ncard + (D ∩ p ⁻¹' {y₀}).ncard := by
      exact_mod_cast hh
    linarith [hC.count, hD.count]
  let e := Fintype.equivFin F
  refine ⟨Fintype.card F, hn, fun j => (e.symm j).val, ?_, ?_⟩
  · intro j
    rw [union_inter_distrib_right]
    exact (e.symm j).property
  intro x hx hxb
  obtain ⟨y, hy, hd⟩ := hnear x hx hxb
  have hyb : inBox ξ (1 + 5 * b) y := by
    intro i
    have habs := (abs_norm_sub_norm_le (ξ x i) (ξ y i)).trans (hcoord x y i)
    linarith [(abs_le.mp habs).1, hxb i]
  obtain ⟨z, hz, hyz⟩ : ∃ z ∈ F, dist y z ≤ L := by
    rcases hy with hy | hy
    · obtain ⟨z, hz, hdist⟩ := hC.near_mark hy hyb
      exact ⟨z, Or.inl hz, hdist⟩
    · obtain ⟨z, hz, hdist⟩ := hD.near_mark hy hyb
      exact ⟨z, Or.inr hz, hdist⟩
  refine ⟨e ⟨z, hz⟩, ?_⟩
  simpa using (dist_triangle x y z).trans (add_le_add hd.le hyz)

/-- No lateral equality is possible, including at the two cuts. -/
theorem walls_of_ball_estimate [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S C D : Set X} (hb : 0 < b) (hε : 0 < ε) (hq : 0 ≤ q)
    (hδ : 2 * Real.sqrt ε ≤ b)
    (hsize : 2 * Real.sqrt ε + L ≤ (2 + 6 * Real.sqrt q) * b / (128 * (1 + q)^2))
    (hcoord : ∀ x y i, ‖ξ x i - ξ y i‖ ≤ dist x y)
    (hC : CutControl C p y₀ ξ b L q) (hD : CutControl D p y₀ ξ b L q)
    (harea : μ.real S ≤ 2 * ε)
    (hball : ∀ x ∈ S, inBox ξ (1 + 4 * b) x →
      Disjoint (ball x (2 * Real.sqrt ε)) (C ∪ D) →
      Real.pi * (2 * Real.sqrt ε)^2 ≤ μ.real (S ∩ ball x (2 * Real.sqrt ε))) :
    ∃ R : ι → ℝ, (∀ i, R i ∈ Ioo (1 + 2 * b) (1 + 3 * b)) ∧
      ∀ x ∈ S ∪ (C ∪ D), (∀ i, ‖ξ x i‖ ≤ R i) → ∀ i, ‖ξ x i‖ < R i := by
  obtain ⟨n, hn, sample, _, hcover⟩ :=
    cut_samples hδ hcoord hC hD (near_cuts hε harea hball)
  refine lateral_walls _ ξ b q hb hq n hn (fun j => ξ (sample j)) ?_
  intro x hx hbox
  obtain ⟨j, hj⟩ := hcover x hx hbox
  exact ⟨j, fun i => (hcoord x _ i).trans (hj.trans hsize)⟩

end SharpLN.Strips
