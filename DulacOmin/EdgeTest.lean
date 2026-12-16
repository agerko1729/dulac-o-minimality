module

public import DulacOmin.Cuts
public import DulacOmin.FamiliesUnion
public import DulacOmin.EndpointsCompact
public import Hilbert16.Interior.PlaneLocus

@[expose] public section

/-!
# Definable tests for a compactly presented tangent edge

The Hilbert16 stratification bounds the number of analytic arcs.
To place tangent arcs inside jointly definable tests we retain the
auxiliary variables of each regular analytic locus. We do not
require its component labels to be definable functions of the field.
-/

noncomputable section

open Set Function Filter Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
open scoped Topology

namespace DulacOmin.Cuts

variable {A P X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {T : Set Atom} {V : A × Plane → Plane}

def tangentTest (L : P × X →L[ℝ] Y × Plane) (v : Plane) : Prop :=
  ∀ w, (L (0, w)).1 = 0 → det v (L (0, w)).2 = 0

theorem tangentTest_definable :
    Definable T {z : (P × X →L[ℝ] Y × Plane) × Plane | tangentTest z.1 z.2} := by
  let k := DefMap.var (T := T) (X := ((P × X →L[ℝ] Y × Plane) × Plane) × X)
  let v := k.fst.snd
  let d := k.fst.fst.eval ((DefMap.const (0 : P)).pair k.snd)
  let h := (v.fst.smul d.snd.snd).sub (v.snd.smul d.snd.fst)
  exact ((d.fst.test .origin).imp (h.test .origin)).every

variable {U : Set (P × X)} {F : P × X → Y × Plane}

def tangentRelation (V : A × Plane → Plane) (U : Set (P × X)) (F : P × X → Y × Plane) :
    Set (((A × P) × Plane) × X) :=
  {w | let z := (w.1.1.2, w.2)
    z ∈ U ∧ F z = (0, w.1.2) ∧ tangentTest (fderiv ℝ F z) (V (w.1.1.1, w.1.2))}

theorem tangentRelation_definable (hv : DefMap T univ V) (hf : DefMap T U F)
    (ho : IsOpen U) (ha : AnalyticOnNhd ℝ F U) : Definable T (tangentRelation V U F) := by
  let k := DefMap.var (T := T) (X := ((A × P) × Plane) × X)
  let z := k.fst.fst.snd.pair k.snd
  let w := (k.fst.fst.fst.pair k.fst.snd).map hv
  let d := z.test hf.domain
  let r := z.restrict d (subset_univ _)
  have hd := hf.derivative ho (fun _ h => (ha _ h).differentiableAt)
  have hh := (hd.comp r (fun _ h => h)).pair (w.restrict d (subset_univ _))
  have h₁ := hh.preimage tangentTest_definable
  have h₂ := (z.pair ((DefMap.const (0 : Y)).pair k.fst.snd)).test hf.graph
  let K := {q : ((A × P) × Plane) × X | (q.1.1.2, q.2) ∈ U}
  let S := {q : ((A × P) × Plane) × X | F (q.1.1.2, q.2) = (0, q.1.2)}
  let L := {q : ((A × P) × Plane) × X |
    tangentTest (fderiv ℝ F (q.1.1.2, q.2)) (V (q.1.1.1, q.1.2))}
  have he : tangentRelation V U F = (K ∩ S) ∩ (K ∩ L) := by
    ext q
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  rw [he]
  exact h₂.inter h₁

def tangentTests (hv : DefMap T univ V) (hf : DefMap T U F)
    (ho : IsOpen U) (ha : AnalyticOnNhd ℝ F U) : Monotone.Tests T V where
  label := space P
  idx := Unit
  aux _ := space X
  relation _ := tangentRelation V U F
  definable _ := tangentRelation_definable hv hf ho ha
  tangent a p _ b z t hn hb hz he := by
    obtain ⟨hi, _, h⟩ := he.self_of_nhds
    have hd := (ha _ hi).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t
      ((hasDerivAt_const t p).prodMk hz.hasDerivAt) rfl
    have ho' := ((hasDerivAt_const t (0 : Y)).prodMk hb.hasDerivAt)
    have hw := hd.unique (ho'.congr_of_eventuallyEq (he.mono (fun _ hv' => hv'.2.1)))
    have ht := h _ (congrArg Prod.fst hw)
    rw [hw] at ht
    obtain ⟨r, hr⟩ := parallel_of_det hn ht
    exact ⟨r, hr.symm ▸ hb.hasDerivAt⟩

theorem compact_tangentTests (hv : DefMap T univ V) {K : Set (P × X)}
    {f : P × X → Y} {u : P × X → Plane}
    (hk : IsCompact K) (hf : AnalyticOnNhd ℝ f K) (hu : AnalyticOnNhd ℝ u K) :
    ∃ D : Monotone.Tests T V, ∀ a p, ∃ b, ∀ x, (p, x) ∈ K → f (p, x) = 0 →
      ¬Geometry.Crossing (fun t => f (p, t)) (fun t => u (p, t)) (fun y => V (a, y)) x →
      u (p, x) ∈ D.points a b := by
  let F := fun z => (f z, u z)
  have hF : AnalyticOnNhd ℝ F K := fun z hz => (hf z hz).prod (hu z hz)
  obtain ⟨U, ho, hs, ha, hdef⟩ := compact_analytic_graph (T := T) hk hF
  refine ⟨tangentTests hv hdef ho ha, fun a p => ⟨p, ?_⟩⟩
  intro x hK he hnc
  refine ⟨(), x, hs hK, Prod.ext he rfl, ?_⟩
  intro w hw
  have hd := (hF (p, x) hK).differentiableAt.hasFDerivAt.comp
    (f := fun t => (p, t)) x (hasFDerivAt_prodMk_right p x)
  have h₁ : fderiv ℝ (fun t => f (p, t)) x w = (fderiv ℝ F (p, x) (0, w)).1 :=
    DFunLike.congr_fun hd.fst.fderiv w
  have h₂ : fderiv ℝ (fun t => u (p, t)) x w = (fderiv ℝ F (p, x) (0, w)).2 :=
    DFunLike.congr_fun hd.snd.fderiv w
  by_contra h
  exact hnc ⟨w, h₁.trans hw, by rw [h₂]; exact h⟩

end DulacOmin.Cuts
