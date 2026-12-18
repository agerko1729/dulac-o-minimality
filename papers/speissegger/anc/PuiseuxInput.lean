module
public import PuiseuxFrame
public import PuiseuxReduction
public import Speissegger.Analytic.Input

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open Hilbert16.Projection

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {a : A} {V : A × Question.Plane → Question.Plane}

/-- The parameter is fixed. The only variable entering the horizontal
germ is distance from the limiting abscissa, with one selected sign. -/
theorem fixed_inputs (hv : AnalyticOnNhd ℝ V ({a} ×ˢ Metric.closedBall 0 1))
    (U : Generic (Recovery.compactSystem {a} V hv).Index)
    (hr : Speissegger.Terminal.Regular (Recovery.compactSystem {a} V hv) U) :
    ∃ C : Clock U, Tendsto C.τ U.base (𝓝[>] 0) ∧
      (Regular U.filter (Test.side C) Test.ordinate (Test.q C) ∨
        Annular U.filter (Test.side C) Test.ordinate (Test.q C)) := by
  let S := Recovery.compactSystem {a} V hv
  have hk : Metric.closedBall (0 : Question.Plane) 1 ∈ U.filter.map Prod.snd :=
    U.inside.mono fun _ h => Metric.ball_subset_closedBall h
  obtain ⟨p,hp,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hk
  change Tendsto (Prod.snd : Point S.Index → Question.Plane) U.filter (𝓝 p) at ht
  have h₁ : Tendsto (Prod.snd : Line S.Index → ℝ) U.line (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp ht
  have h₂ := (continuous_snd.tendsto p).comp ht
  change Tendsto (Test.ordinate (I := S.Index)) U.filter (𝓝 p.2) at h₂
  obtain ⟨d,hd⟩ := U.direction (fun _ => p.1)
  let C : Clock U := ⟨fun _ => p.1,d,hd⟩
  have hc : Tendsto C.τ U.base (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,C.positive⟩
    have h := ((Prepare.real_limit (RealExpr.point U) h₁).sub_const p.1).abs
    simp only [sub_self,abs_zero] at h
    exact h.congr' (EventuallyEq.symm C.abs_eq)
  let x := Test.side C
  let y := Test.ordinate (I := S.Index)
  let B := fun z : Question.Plane => (a,(p.1 + sign d*z.1,z.2))
  have hB : AnalyticAt ℝ B (0,p.2) :=
    analyticAt_const.prod ((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).prod analyticAt_snd)
  have hV : AnalyticAt ℝ (V ∘ B) (0,p.2) :=
    (hv (a,p) ⟨rfl,hp⟩).comp_of_eq hB (by simp [B])
  have hid (z : Point S.Index) : sign d * x z = C.offset (project z) := by
    change sign d * Base.side d p.1 z.2.1 = z.2.1-p.1
    rw [side_mul,← mul_assoc,sign_inv,one_mul]
  have he (z : Point S.Index) : V (B (x z,y z)) = Test.field S z := by
    change V (a,(p.1 + sign d*x z,z.2.2)) = V (z.1.val,z.2)
    have ha : z.1.val = a := z.1.property.1
    rw [ha,hid]
    change V (a,(p.1 + (z.2.1-p.1),z.2.2)) = V (a,z.2)
    rw [add_sub_cancel,Prod.eta]
  let P := fun z => (Test.field S z).1
  let Q := fun z => C.offset (project z) * (Test.field S z).2
  have hP : Form U.filter x y p.2 P := by
    let F := fun z => (V (B z)).1
    refine ⟨0,fun t => F (0,t),1,one_pos,F,analyticAt_fst.comp hV,fun _ => rfl,?_⟩
    exact .of_forall fun z => by simp only [H_zero,div_one,H_one,F,P,he]
  have hQ : Form U.filter x y p.2 Q := by
    let F := fun z => sign d*z.1*(V (B z)).2
    refine ⟨0,fun t => F (0,t),1,one_pos,F,(analyticAt_const.mul analyticAt_fst).mul
      (analyticAt_snd.comp hV),fun _ => rfl,?_⟩
    exact .of_forall fun z => by simp only [H_zero,div_one,H_one,F,Q,he,hid]
  have alt := reduction _ U.filter x y P Q p.2 ((Test.lift_side C hc).mono_left U.tested_le)
    h₂ (fun _ h => (Test.free C hc h).filter_mono U.tested_le) hP hQ (hr.nz.filter_mono U.tested_le)
  exact ⟨C,hc,alt.imp And.right And.right⟩

end Speissegger.Puiseux
