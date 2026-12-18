module
public import PuiseuxPassage
public import FixedResidual
public import FixedInput

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Question FamilyQuestion DulacOmin InitialValue
variable {a b : Plane} {V : Plane → Plane}

/-- A fixed-field proof of the endpoint graph. It uses scalar coverage
on singleton parameter sets and neither of the general family reductions. -/
theorem fixed_graph (hv : AnalyticOnNhd ℝ V (Icc a.1 b.1 ×ˢ Icc a.2 b.2))
    (hd : Definable sourceAtoms (Fixed.region a b V)) :
    Definable sourceAtoms {z : Plane × Plane | Reaches (Fixed.region a b V) (Fixed.slope V) z.1 z.2} := by
  let D := Fixed.region a b V
  let f := Fixed.slope V
  let E := {z : Plane × Plane | Reaches D f z.1 z.2}
  change Definable sourceAtoms E
  by_cases h : Rectangle.Good a b
  · let M := {z : Plane × Plane | Dulac.Surface.Runs (velocity f) D z.1 z.2}
    have hm : Definable sourceAtoms M := Rectangle.forward h hv hd
    have he : E = M ∪ ({z | (z.2,z.1) ∈ M} ∪ {z | z.1 ∈ D ∧ z.1 = z.2}) :=
      Set.ext fun _ => reaches_iff
    rw [he]
    let p := DefMap.var (T := sourceAtoms) (X := Plane × Plane)
    exact hm.union (((p.snd.pair p.fst).test hm).union
      ((p.fst.test hd).inter (Returns.plane_eq p.fst p.snd)))
  have he : E = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨⟨hx,hy⟩,_⟩ := Reaches.start hz
    exact h ⟨hx.1.trans hx.2,hy.1.trans hy.2⟩
  rw [he]
  exact Definable.empty

theorem fixed (U : Set (ℝ → ℝ)) : Fixed.Claim (expanded U) := by
  intro a b V ha
  have hV : AnalyticOnNhd ℝ V (Fixed.region a b V) := fun p hp =>
    ha p ⟨Ioo_subset_Icc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩
  have ho : IsOpen (Fixed.region a b V) := isOpen_iff_mem_nhds.mpr fun p hp =>
    inter_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp.1) ((hV p hp).continuousAt.fst.eventually_ne hp.2)
  have hf : AnalyticOnNhd ℝ (Fixed.slope V) (Fixed.region a b V) := by
    intro p hp
    exact (analyticAt_snd.comp (hV p hp)).div (analyticAt_fst.comp (hV p hp)) hp.2
  have hd : DefMap sourceAtoms (Fixed.region a b V) (Fixed.slope V) :=
    (Fixed.given_slope ha).global.definable
  exact Fixed.residual ho hf hd.domain (fixed_graph ha hd.domain) U

end Speissegger.Puiseux
