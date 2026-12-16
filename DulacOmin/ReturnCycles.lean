module

public import DulacOmin.ReturnPeriodic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Joint definability of limit cycles

Compactness replaces an arbitrary open isolating neighborhood by a
tube of positive radius. The test quantifies over all points on the
candidate competing orbit, as required for isolation of whole orbits.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
namespace DulacOmin.Returns

def SameCycle (X : Plane → Plane) (x y : Plane) : Prop :=
  ∃ C, IsLimitCycle X C ∧ x ∈ C ∧ y ∈ C

def IsolatedAt (X : Plane → Plane) (x : Plane) (ε : ℝ) : Prop :=
  ∀ p, SameOrbit X p p → (∀ z, SameOrbit X p z → ∃ w, SameOrbit X x w ∧ dist z w < ε) →
    SameOrbit X x p

theorem cycle_iff {X : Plane → Plane} (hX : LocallyLipschitz X) (x y : Plane) :
    SameCycle X x y ↔ SameOrbit X x y ∧ ∃ ε, 0 < ε ∧ IsolatedAt X x ε := by
  constructor
  · rintro ⟨C,⟨hC,U,ho,hs,hu⟩,hx,hy⟩
    obtain ⟨ε,hε,hU⟩ := hC.isCompact.exists_thickening_subset_open ho hs
    refine ⟨⟨C,hC,hx,hy⟩,ε,hε,?_⟩
    rintro p ⟨D,hD,hp,_⟩ hz
    have hs' : D ⊆ U := by
      intro z h
      obtain ⟨w,hw,hd⟩ := hz z ⟨D,hD,hp,h⟩
      exact hU (Metric.mem_thickening_iff.mpr ⟨w,(same_iff_mem hX hC hx).mp hw,hd⟩)
    exact ⟨C,hC,hx,hu D hD hs' ▸ hp⟩
  rintro ⟨⟨C,hC,hx,hy⟩,ε,hε,hi⟩
  refine ⟨C,⟨hC,Metric.thickening ε C,Metric.isOpen_thickening,Metric.self_subset_thickening hε C,
    ?_⟩,hx,hy⟩
  intro D hD hs
  obtain ⟨p,hp⟩ := hD.isConnected.nonempty
  have h := hi p ⟨D,hD,hp,hp⟩ fun z hz => by
    obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp (hs ((same_iff_mem hX hD hp).mp hz))
    exact ⟨w,⟨C,hC,hx,hw⟩,hd⟩
  exact hD.eq_of_meet hC hX ⟨p,hp,(same_iff_mem hX hC hx).mp h⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {T : Set Atom} {d : ℕ}

theorem dist_definable {f g : A → Plane} {e : A → ℝ}
    (hf : DefMap T univ f) (hg : DefMap T univ g) (he : DefMap T univ e) :
    Definable T {x | dist (f x) (g x) < e x} := by
  have hr {u v : A → ℝ} (hu : DefMap T univ u) (hv : DefMap T univ v) :
      Definable T {x | dist (u x) (v x) < e x} := by
    have ha : {x | dist (u x) (v x) < e x} =
        {x | u x - v x < e x} ∩ {x | v x - u x < e x} := by
      ext x
      simp only [mem_ofPred_eq,mem_inter_iff,Real.dist_eq,abs_lt]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [ha]
    exact ((hu.sub hv).less he).inter ((hv.sub hu).less he)
  simp only [Prod.dist_eq,max_lt_iff]
  exact (hr hf.fst hg.fst).inter (hr hf.snd hg.snd)

theorem isolation_definable (ho : Definable T (periodicPairs V)) :
    Definable T {u : A × Plane | ∃ ε, 0 < ε ∧ IsolatedAt (fun z => V (u.1,z)) u.2 ε} := by
  let B := (A × Plane) × ℝ
  let z := DefMap.var (T := T) (X := (B × Plane) × Plane)
  let w := DefMap.var (T := T) (X := ((B × Plane) × Plane) × Plane)
  let p := DefMap.var (T := T) (X := B × Plane)
  let e := DefMap.var (T := T) (X := B)
  have hxw := (w.fst.fst.fst.fst.fst.pair (w.fst.fst.fst.fst.snd.pair w.snd)).test ho
  have hzw := dist_definable w.fst.snd w.snd w.fst.fst.fst.snd
  have hpz := (z.fst.fst.fst.fst.pair (z.fst.snd.pair z.snd)).test ho
  have hpp := (p.fst.fst.fst.pair (p.snd.pair p.snd)).test ho
  have hxp := (p.fst.fst.fst.pair (p.fst.fst.snd.pair p.snd)).test ho
  have hnear := (hpz.imp (hxw.inter hzw).ex).every
  exact ((e.snd.test Definable.positive).inter (hpp.imp (hnear.imp hxp)).every).ex

def cyclePairs (V : A × Plane → Plane) : Set (A × Ends) :=
  {w | SameCycle (fun z => V (w.1,z)) w.2.1 w.2.2}

theorem cycles_definable (hm : SquarePassage T) (hbound : PlanarBound T)
    (hp : PolynomialFamily d V) (hv : DefMap T univ V) : Definable T (cyclePairs V) := by
  have ho := periodic_definable hm hbound hp hv
  have he : cyclePairs V = periodicPairs V ∩
      {w | ∃ ε, 0 < ε ∧ IsolatedAt (fun z => V (w.1,z)) w.2.1 ε} := by
    ext ⟨a,x,y⟩
    have ha : ContDiff ℝ 1 (fun z => V (a,z)) :=
      contDiff_iff_contDiffAt.mpr fun z => (hp.analytic a z (mem_univ _)).contDiffAt
    exact cycle_iff ha.locallyLipschitz x y
  rw [he]
  let q := DefMap.var (T := T) (X := A × Ends)
  exact ho.inter ((q.fst.pair q.snd.fst).test (isolation_definable ho))

end DulacOmin.Returns
