module
public import FixedQuestion
public import Speissegger.InitialValue.Unique
public import Dulac.Flow.GermAlong
public import DulacOmin.EndpointsTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Fixed
open Question FamilyQuestion
set_option autoImplicit false

open InitialValue

/-- The signed parameter fixes the horizontal displacement over a unit interval. -/
def speed (f : Plane → ℝ) (p : ℝ × Plane) : Plane := p.1 • velocity f p.2

variable {f : Plane → ℝ} {D : Set Plane}

theorem reaches_of_scaled {a : ℝ} {η : ℝ → Plane}
    (hd : ∀ t ∈ Icc 0 1, HasDerivAt η (speed f (a,η t)) t)
    (hm : MapsTo η (Icc 0 1) D) :
    Reaches D f (η 0) ((η 0).1+a,(η 1).2) := by
  have hz (t) (ht : t ∈ Icc 0 1) : HasDerivAt (fun s => (η s).1 - s*a) 0 t := by
    have hh := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    simpa [speed,velocity,Function.comp_def] using hh.fun_sub ((hasDerivAt_id' t).mul_const a)
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn (fun s => (η s).1-s*a) (Icc 0 1) from
      fun s hs => (hz s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hz s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  have hh : (η 0).1 + a = (η 1).1 := by linarith
  rw [hh,Prod.eta]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hk : Dulac.Surface.Runs (-velocity f) D (η 0) (η 1) := by
      refine DulacOmin.runs_of_speed zero_lt_one (v := fun _ => -a) continuousOn_const
        (fun _ _ => neg_pos.mpr ha) ?_ hm
      intro t ht
      simpa [speed] using hd t ht
    have hr := Hilbert16.Assembly.reverse_run hk
    rw [neg_neg] at hr
    exact (reaches_of_runs hr).symm
  · have hu (t) (ht : t ∈ Icc 0 1) : HasDerivAt η 0 t := by simpa [speed] using hd t ht
    rw [constant_of_has_deriv_right_zero
      (show ContinuousOn η (Icc 0 1) from fun s hs => (hu s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)]
    exact Reaches.self (hm (left_mem_Icc.mpr zero_le_one))
  · exact reaches_of_runs (DulacOmin.runs_of_speed zero_lt_one (v := fun _ => a)
      continuousOn_const (fun _ _ => ha) hd hm)

theorem scaled_of_reaches {x : Plane} {s y : ℝ} (h : Reaches D f x (s,y))
    (hf : AnalyticOnNhd ℝ f D) :
    ∃ η : ℝ → Plane, η 0 = x ∧ MapsTo η (Icc 0 1) D ∧
      ∀ t ∈ Icc 0 1, Dulac.GermFlow.Solution (speed f) (s-x.1) η t := by
  obtain ⟨u,hx,_,hu⟩ := h
  let r := fun t => x.1 + t*(s-x.1)
  let η := fun t => (r t,u (r t))
  have hm (t) (ht : t ∈ Icc 0 1) : r t ∈ uIcc x.1 s := by
    dsimp only [r]
    rcases le_total x.1 s with hl | hl
    · rw [uIcc_of_le hl]
      constructor <;> nlinarith [ht.1,ht.2]
    · rw [uIcc_of_ge hl]
      constructor <;> nlinarith [ht.1,ht.2]
  have hd (t) : HasDerivAt r (s-x.1) t := by
    simpa [r] using ((hasDerivAt_id' t).mul_const (s-x.1)).const_add x.1
  refine ⟨η,by simp [η,r,hx],fun t ht => (hu _ (hm t ht)).1,fun t ht => ?_⟩
  exact ⟨(hu _ (hm t ht)).lift.scomp t (hd t),
    analyticAt_fst.smul (analyticAt_const.prod ((hf (η t) (hu _ (hm t ht)).1).comp
      (f := Prod.snd) (x := (s-x.1,η t)) analyticAt_snd))⟩

end Speissegger.Fixed
