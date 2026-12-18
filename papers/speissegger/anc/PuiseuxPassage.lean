module
public import PuiseuxConjugate
public import PuiseuxPartition
public import DulacOmin.ReturnDefinable

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Question DulacOmin Dulac.Surface
namespace Rectangle

variable {a b : Plane} {V : Plane → Plane}

theorem named_lift (a b : Plane) : DefMap sourceAtoms univ (lift a b) :=
  (DefMap.const (center a b)).add (DefMap.linear (scale (radius a b)))

theorem named_lower (a b : Plane) : DefMap sourceAtoms univ (lower a b) :=
  (DefMap.var.sub (DefMap.const (center a b))).map (DefMap.linear (backscale a b))

theorem Good.horizontal (h : Good a b) {z : Plane} (hz : lift a b z ∈ Fixed.region a b V) :
    (field a b V z).1 ≠ 0 :=
  mul_ne_zero (inv_ne_zero h.r₁.ne') (mul_ne_zero hz.2 hz.2)

theorem forward (h : Good a b) (hv : AnalyticOnNhd ℝ V (Icc a.1 b.1 ×ˢ Icc a.2 b.2))
    (hd : Definable sourceAtoms (Fixed.region a b V)) :
    Definable sourceAtoms {z : Plane × Plane |
      Runs (InitialValue.velocity (Fixed.slope V)) (Fixed.region a b V) z.1 z.2} := by
  let S := Fixed.region a b V
  let B : Set Plane := {0}
  let F := field a b V
  let W := fun w : Plane × Plane => F w.2
  let D := {w : Plane × Plane | lift a b w.2 ∈ S}
  let p := fun _ : Plane => (0 : Plane)
  let q := DefMap.var (T := sourceAtoms) (X := Plane × Plane)
  have hB : Definable sourceAtoms B := Returns.plane_eq DefMap.var (DefMap.const (0 : Plane))
  have hW : AnalyticOnNhd ℝ W (B ×ˢ Metric.closedBall (0 : Plane) 1) :=
    fun z hz => ((h.analytic hv) z.2 hz.2).comp analyticAt_snd
  have hD : Definable sourceAtoms D := (q.snd.map (named_lift a b)).test hd
  have hs : D ⊆ (p ⁻¹' B) ×ˢ Metric.ball 0 1 := fun _ hz => ⟨rfl,h.inside hz.1⟩
  have hm := Recovery.analytic_square_pull_x (fixed_coverage (0 : Plane))
    isCompact_singleton hB hW (DefMap.const (0 : Plane)) hD hs
  have hn := ((DefMap.const (0 : Plane)).pair
    ((q.fst.map (named_lower a b)).pair (q.snd.map (named_lower a b)))).test hm
  have he : {z | lift a b z ∈ S ∧ (F z).1 ≠ 0} = lift a b ⁻¹' S :=
    Set.ext fun _ => ⟨And.left,fun hz => ⟨hz,h.horizontal hz⟩⟩
  change Definable sourceAtoms {z : Plane × Plane | Runs F {v | lift a b v ∈ S ∧ (F v).1 ≠ 0}
    (lower a b z.1) (lower a b z.2)} at hn
  rw [he] at hn
  have hV : ContinuousOn V S :=
    hv.continuousOn.mono fun _ hz => ⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.1.2⟩
  simpa only [F,S,h.runs hV] using hn

end Rectangle

end Speissegger.Puiseux
