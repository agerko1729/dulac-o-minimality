module
public import PuiseuxPowers
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {a b : ℝ → ℝ} {v w : ℝ}

theorem Conv.congr (h : Conv b v) (he : b =ᶠ[𝓝[>] 0] a) : Conv a v := by
  obtain ⟨r,hr,B,ha,hv,hb⟩ := h
  exact ⟨r,hr,B,ha,hv,he.symm.trans hb⟩

theorem Conv.limit (h : Conv b v) : Tendsto b (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨r,hr,B,ha,rfl,he⟩ := h
  exact (ha.continuousAt.tendsto.comp (H_lim hr)).congr' (show b =ᶠ[𝓝[>] 0] _ from he).symm

theorem Conv.germ (h : Conv b v) : Germ b :=
  ⟨0,v,b,h,.of_forall fun x => by simp⟩

theorem Conv.const (v : ℝ) : Conv (fun _ => v) v :=
  ⟨1,one_pos,fun _ => v,analyticAt_const,rfl,.of_forall fun _ => rfl⟩

theorem Conv.power {r : ℚ} (hr : 0 < r) : Conv (H r) 0 :=
  ⟨r,hr,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩

theorem Conv.combine (ha : Conv a v) (hb : Conv b w) {F : ℝ × ℝ → ℝ}
    (hf : AnalyticAt ℝ F (v,w)) : Conv (fun x => F (a x,b x)) (F (v,w)) := by
  obtain ⟨r,hr,A,hA,he,ha⟩ := ha
  obtain ⟨s,hs,B,hB,hi,hb⟩ := hb
  obtain ⟨t,m,n,ht,hm,hn,rfl,rfl⟩ := common hr hs
  have h₁ : AnalyticAt ℝ (fun z : ℝ => A (z^m)) 0 :=
    hA.comp_of_eq (analyticAt_id.fun_pow _) (zero_pow hm.ne')
  have h₂ : AnalyticAt ℝ (fun z : ℝ => B (z^n)) 0 :=
    hB.comp_of_eq (analyticAt_id.fun_pow _) (zero_pow hn.ne')
  have h₃ : (A (0^m),B (0^n)) = (v,w) := by rw [zero_pow hm.ne',zero_pow hn.ne',he,hi]
  refine ⟨t,ht,fun z => F (A (z^m),B (z^n)),hf.comp_of_eq (h₁.prod h₂) h₃,congrArg F h₃,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin] with x h₁ h₂ hx
  rw [h₁,h₂,H_nat hx,H_nat hx]

theorem Conv.add (ha : Conv a v) (hb : Conv b w) : Conv (fun x => a x+b x) (v+w) :=
  ha.combine hb (F := fun p => p.1 + p.2) (analyticAt_fst.add analyticAt_snd)

theorem Conv.mul (ha : Conv a v) (hb : Conv b w) : Conv (fun x => a x*b x) (v*w) :=
  ha.combine hb (F := fun p => p.1 * p.2) (analyticAt_fst.mul analyticAt_snd)

theorem Conv.scale (h : Conv b v) {r : ℚ} (hr : 0 ≤ r) :
    Conv (fun x => H r x * b x) (if r = 0 then v else 0) := by
  rcases hr.eq_or_lt with e | e
  · subst r
    simpa using h
  · simpa [e.ne'] using (Conv.power e).mul h

theorem Conv.smooth (h : Conv b v) :
    (∀ᶠ x in 𝓝[>] (0:ℝ), DifferentiableAt ℝ b x) ∧ Conv (euler b) 0 := by
  obtain ⟨r,hr,B,ha,_,he⟩ := h
  have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt b (deriv B (H r x) * ((r:ℝ)*H r x/x)) x := by
    filter_upwards [(eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr he,(H_lim hr).eventually ha.eventually_analyticAt,
      self_mem_nhdsWithin] with x he ha hx
    exact (ha.differentiableAt.hasDerivAt.comp x (H_deriv hx r)).congr_of_eventuallyEq he
  refine ⟨hd.mono fun _ h => h.differentiableAt,r,hr,fun t => deriv B t * ((r:ℝ)*t),
    ha.deriv.mul (analyticAt_const.mul analyticAt_id),by simp,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin] with x h hx
  rw [euler,h.deriv]
  change 0 < x at hx
  field_simp

theorem Conv.euler (h : Conv b v) : Conv (Puiseux.euler b) 0 := h.smooth.2

end Speissegger.Puiseux
