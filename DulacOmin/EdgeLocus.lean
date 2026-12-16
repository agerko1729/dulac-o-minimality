module

/-
Copyright (C) 2026 by Alex Gerko.
Adapted from Hilbert16/Interior/PlaneLocus.lean and PlaneTests.lean
at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 of
https://github.com/agerko1729/hilbert-16-uniform (0BSD).
-/

public import DulacOmin.Edges
public import Hilbert16.Interior.PlaneTests

@[expose] public section

/-!
# Horizontal graphs from regular loci

The Hilbert16 proof permits projecting on either axis. Here the first
projection alone is tested. In the inactive case the image lies on a
vertical line. In the active case we obtain a graph with the first
coordinate as its parameter. Points of coincidence are retained in a
specified tangent test set.
-/

noncomputable section

open Set Function Dulac Hilbert16 Hilbert16.Geometry Hilbert16.GlobalGraph
open Hilbert16.Geometry.PlaneTests Hilbert16.TangentDirections

namespace DulacOmin.Cuts

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {s : Set X} {V : Plane → Plane} {Z : Set Plane}

theorem image_edge {F : X → Y} {u : X → Plane} (hV : AnalyticOnNhd ℝ V univ)
    (hZ : ∀ x ∈ s, ¬Crossing F u V x → u x ∈ Z)
    (h : Locus F s) (hu : AnalyticOnNhd ℝ u s) (he : ∀ x ∈ s, LowRank F u x)
    (ha : UniformTest s (Active F u true)) (hz : UniformTest s (fun x => V (u x) = 0))
    (hc : UniformTest s (Crossing F u V)) : Edge V Z (u '' s) := by
  rcases hz with hz | hz
  · apply Edge.rest
    rintro _ ⟨x, hx, rfl⟩
    exact hz x hx
  rcases ha with ha | ha
  swap
  · let g := fun x => (u x).1
    have hg : AnalyticOnNhd ℝ g s := fun _ hx => analyticAt_fst.comp (hu _ hx)
    have hs : (g '' s).Subsingleton := by
      apply h.constant hg
      intro x hx v hv
      have hd := (hu _ hx).differentiableAt.hasFDerivAt.fst.fderiv
      change fderiv ℝ (fun x => (u x).1) x v = 0
      rw [hd]
      by_contra! hn
      exact ha x hx ⟨v, hv, hn⟩
    apply Edge.vertical hV
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hs (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have hh := projects_of_lowRank h hu ha he
  obtain ⟨S, hS, hs⟩ := hh.graph
  have heq : u '' s = S.f '' S.I := by
    rw [hS, image_image]
    exact image_congr hs
  have hfst : ∀ x ∈ S.I, (S.f x).1 = x := by
    rw [hS]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hs x hx]
    rfl
  rw [heq]
  rcases hc with hc | hc
  · apply Edge.transverse_graph hV S.op S.intv S.analytic hfst
    rw [hS]
    rintro _ ⟨x, hx, rfl⟩
    exact (crossing_graph hh hs hx).mp (hc x hx)
  apply Edge.tangent_graph hV S.op S.intv S.analytic hfst
  · rw [← heq]
    rintro _ ⟨x, hx, rfl⟩
    exact hZ x hx (hc x hx)
  rw [hS]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(hs x hx) ▸ hz x hx, not_ne_iff.mp fun h' => hc x hx ((crossing_graph hh hs hx).mpr h')⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P × X → Y} {u w : P × X → Plane} {B : Y →L[ℝ] X} {p : P}

theorem tests_edge (hV : AnalyticOnNhd ℝ V univ)
    (hZ : ∀ x ∈ s, ¬Crossing (slice F p) (slice u p) V x → u (p,x) ∈ Z)
    (hs : GlobalGraph.Locus (slice F p) s)
    (hF : ∀ x ∈ s, AnalyticAt ℝ F (p,x)) (hu : ∀ x ∈ s, AnalyticAt ℝ u (p,x))
    (hm : ∀ x ∈ s, minor F B (p,x) ≠ 0)
    (hv : ∀ x ∈ s, ∃ b : ℝ, b ≠ 0 ∧ w (p,x) = b • V (u (p,x)))
    (he : ∀ x ∈ s, LowRank (slice F p) (slice u p) x)
    (ht : ∀ b, UniformTest s (fun x => test F u w B b (p,x) = 0)) :
    Edge V Z (slice u p '' s) := by
  apply image_edge hV hZ hs (fun x hx => (hu _ hx).comp (analyticAt_const.prod analyticAt_id)) he
  · apply infer_not (ht (some (some true)))
    intro x hx
    rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
    simp only [Active,not_exists,not_and,not_not,row]
    rfl
  · apply infer_test (ht none)
    intro x hx
    obtain ⟨b,hb,hv⟩ := hv x hx
    simp [test,Domain.quad,hv,hb,slice]
  apply infer_not (ht (some none))
  intro x hx
  obtain ⟨b,hb,hv⟩ := hv x hx
  rw [zero (hF _ hx) (hu _ hx) (hm _ hx)]
  simp only [Crossing,not_exists,not_and,not_not,row_none,hv,CutGraph.det_scale,mul_eq_zero,hb,false_or]
  rfl

end DulacOmin.Cuts
