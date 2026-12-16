module

public import DulacOmin.FamiliesUnion
public import DulacOmin.FamiliesWritten
public import Hilbert16.Interior.BridgeGraph

@[expose] public section

/-!
# Anchored passage equations

Take the union of the anchor, the tests for the written rules and
the tests with the ends exchanged. At the actual parameters all
physical subsegments containing this anchor pass one of the tests.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin.Monotone

variable {A P Z ι : Type} [Finite ι]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {V : A × Plane → Plane}

def ruleTest {R : ι → Rule P Z} (hv : DefMap T univ V)
    (hr : ∀ i, DefMap T (R i).dom.U (R i).f) : Monotone.Tests T V where
  label := space (P × Plane)
  idx := ι
  aux _ := space Z
  relation i := {q | Tangency.Test (R i) q.1.1.2.1 (fun v => V (q.1.1.1, v)) q.1.1.2.2 q.1.2 q.2}
  definable i := by
    let k := DefMap.var (T := T) (X := ((A × P × Plane) × Plane) × Z)
    let l := k.fst.fst
    have h := l.fst.pair (l.snd.fst.pair ((l.snd.snd.pair k.fst.snd).pair k.snd))
    exact h.test (Tangency.test_definable hv (hr i))
  tangent a b i u z t hn hu hz h := by
    change ∀ᶠ s in 𝓝 t, Tangency.Test (R i) b.1 (fun v => V (a, v)) b.2 (u s) (z s) at h
    obtain ⟨r, he⟩ := Tangency.lifted_path_tangent hu.hasDerivAt hz.hasDerivAt h.self_of_nhds hn
      (h.mono fun _ h' => h'.2.1)
    exact ⟨r, hu.hasDerivAt.congr_deriv he.symm⟩

def oriented (R : ι → Rule P Z) (i : ι × Bool) :=
  if i.2 then R i.1 else flipRule (R i.1)

variable {R : ι → Rule P Z} (hc : ComponentTheorem T) (hv : DefMap T univ V)
  (hr : ∀ i, Written (defAtoms T) (R i))

omit [Finite ι] in
include hc hr in
theorem oriented_definable (i : ι × Bool) :
    DefMap T (oriented R i).dom.U (oriented R i).f := by
  have hi : Written (defAtoms T) (oriented R i) := by
    unfold oriented
    split
    · exact hr i.1
    exact (hr i.1).flip
  exact (written_definable hc hi).2

def anchor : Monotone.Tests T V :=
  (Tests.singleton T V).union (ruleTest hv (oriented_definable hc hr))

theorem anchor_covers {a : A} {p : P} {x y : Plane} {U : Set Plane}
    (ha : AnalyticOnNhd ℝ (fun y => V (a, y)) univ)
    (hx : V (a, x) ≠ 0) (hy : V (a, y) ≠ 0)
    (h : ∀ x y, Runs (fun v => V (a, v)) U x y →
      ∃ i z, Nonempty (Physical (R i) p (fun v => V (a, v)) (x, y) z))
    (hxy : Tangency.SameLeaf (fun v => V (a, v)) U x y) :
    y ∈ (anchor hc hv hr).points a (x, p, x) := by
  have he := Tests.union_points (Tests.singleton T V) (ruleTest hv (oriented_definable hc hr))
    a x (p, x)
  change (anchor hc hv hr).points a (x, p, x) = _ at he
  rw [he, Tests.singleton_points]
  rcases hxy with rfl | hxy | hyx
  · exact .inl rfl
  · obtain ⟨i, z, ⟨hp⟩⟩ := h _ _ hxy
    exact .inr ⟨(i, true), z, Tangency.physical_test ha hx hy hp⟩
  obtain ⟨i, z, ⟨hp⟩⟩ := h _ _ hyx
  exact .inr ⟨(i, false), z, Tangency.physical_flip_test ha hy hx hp⟩

end DulacOmin.Monotone
