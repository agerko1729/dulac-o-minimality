module

public import PeriodAlteration.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choosing a line of finite order

In a ball of analyticity, select a nearby point with a different
last coordinate and nonzero value. The identity theorem on the
complex line gives finite order at the center.
-/

namespace SharpPeriods.Alteration

open Set Filter Function Metric
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Translation and scaling in the last coordinate
-/

section Changes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a : E → ℂ} {x : E} {b : ℂ}

theorem shift_dom (ha : Regular a x) : Dominant (shift a) (x,b) := by
  let g : E × ℂ → E × ℂ := fun z => (z.1,z.2-a z.1)
  filter_upwards [continuousAt_fst.eventually ha.analytic.eventually_analyticAt] with z hz
  have hg : ContinuousAt g (shift a z) := continuousAt_fst.prodMk
    (continuousAt_snd.sub (hz.continuousAt.comp (x := shift a z) continuousAt_fst))
  refine Full.of_inverse (a := g) ?_ (.of_forall fun _ => by simp [g,shift])
  simpa [g,shift] using hg.tendsto

variable {I : Type} {U : Ultrafilter I}

def Passage.shifted {w : I → E × ℂ} (hw : Tendsto w U (𝓝 (x,b)))
    (ha : Regular a x) (he : a x = b) : Passage U w (x,b) (x,(0 : ℂ)) where
  π := shift a
  seq i := ((w i).1,(w i).2-a (w i).1)
  tends := by
    have h₁ := continuousAt_fst.tendsto.comp hw
    have h₂ := continuousAt_snd.tendsto.comp hw
    simpa [he,comp_def] using h₁.prodMk_nhds (h₂.sub (ha.analytic.continuousAt.tendsto.comp h₁))
  agrees := .of_forall fun i => by simp [shift]
  center := by simp [shift,he]
  regular := ha.shiftMap 0
  dom := shift_dom ha

def scaling (a : E → ℂ) (z : E × ℂ) := (z.1,a z.1 * z.2)

theorem Regular.scaleMap (ha : Regular a x) (b : ℂ) : Regular (scaling a) (x,b) :=
  (PolyMap.fst.regular _).pair ((ha.pre (f := Prod.fst) .fst).mul (PolyMap.snd.regular _))

theorem scale_dom (ha : Regular a x) (hn : ¬ Null a x) : Dominant (scaling a) (x,b) := by
  have hh : AnalyticAt ℂ (fun t : E × ℂ => a t.1) (x,b) := ha.analytic.comp analyticAt_fst
  have hq : ¬ Null (fun t : E × ℂ => a t.1) (x,b) :=
    fun h => hn ((continuousAt_id.prodMk continuousAt_const).eventually h)
  apply Dominant.off hh hq
  filter_upwards [continuousAt_fst.eventually ha.analytic.eventually_analyticAt] with z hz hne
  let g : E × ℂ → E × ℂ := fun t => (t.1,t.2 / a t.1)
  have hd : ContinuousAt (fun t : E × ℂ => a t.1) (scaling a z) :=
    hz.continuousAt.comp (x := scaling a z) continuousAt_fst
  have hg : ContinuousAt g (scaling a z) := continuousAt_fst.prodMk (continuousAt_snd.div hd hne)
  refine Full.of_inverse (a := g) (by simpa [g,scaling,hne] using hg.tendsto) ?_
  filter_upwards [hd.eventually_ne hne] with t ht
  simp [g,scaling,mul_div_cancel₀ _ ht]

omit [NormedSpace ℂ E] in
theorem nonzero_vertical (p : E × ℂ) : ¬ Null (fun t : E × ℂ => t.2-p.2) p := by
  intro h
  have he : (fun t : ℂ => t-p.2) =ᶠ[𝓝 p.2] fun _ => 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually h
  have hd := he.deriv_eq
  simp at hd

end Changes

/-!
## Choosing a line of finite order
-/

section Direction

variable {n : ℕ}

theorem exists_direction {f : Cyl n → ℂ} {p : Cyl n} (hf : Regular f p) (hn : ¬ Null f p) :
    ∃ z : Cyl n, z.2 ≠ 0 ∧ ¬ Null (fun t : ℂ => f (p+t • z)) 0 := by
  obtain ⟨r,hr,hA⟩ := Metric.mem_nhds_iff.mp hf.analytic.eventually_analyticAt
  have hg : Regular (fun t : Cyl n => t.2 - p.2) p :=
    (PolyMap.snd.sub (.const _)).regular _
  have hm := nonzero_mul hf hg hn (nonzero_vertical p)
  obtain ⟨y,hy,hr'⟩ := ((not_eventually.mp hm).and_eventually (ball_mem_nhds p (half_pos hr))).exists
  let z := y-p
  have hne : z.2 ≠ 0 := right_ne_zero_of_mul hy
  have hnz : ‖z‖ < r/2 := by simpa [dist_eq_norm,z] using mem_ball.mp hr'
  refine ⟨z,hne,fun h => left_ne_zero_of_mul hy ?_⟩
  have he : AnalyticOnNhd ℂ (fun t : ℂ => f (p+t • z)) (ball 0 2) := by
    intro t ht
    have h₁ : ‖t‖ < 2 := by simpa using ht
    have h₂ : p+t • z ∈ ball p r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
      nlinarith [norm_nonneg t,norm_nonneg z]
    have hy : AnalyticAt ℂ (fun s : ℂ => p+s • z) t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hA h₂).fun_comp_of_eq hy rfl
  have hh := he.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℂ))
    analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) h
  simpa [z] using hh (show (1 : ℂ) ∈ ball 0 2 by norm_num)

def shear (p z : Cyl n) (t : Cyl n) := p + (t.1,0) + t.2 • z

def unshear (p z : Cyl n) (y : Cyl n) : Cyl n :=
  let b := (y.2-p.2) / z.2
  (y.1-p.1-b • z.1,b)

theorem shear_poly (p z : Cyl n) : PolyMap (shear p z) :=
  ((PolyMap.const p).add (PolyMap.fst.pair (.const 0))).add (PolyMap.snd.smul (.const z))

theorem shear_left {p z : Cyl n} (h : z.2 ≠ 0) : LeftInverse (unshear p z) (shear p z) := by
  intro y
  simp [shear,unshear,h,smul_eq_mul,add_assoc]

theorem shear_right {p z : Cyl n} (h : z.2 ≠ 0) : RightInverse (unshear p z) (shear p z) := by
  intro y
  apply Prod.ext
  · simp [shear,unshear,add_assoc]
  · simp [shear,unshear,smul_eq_mul,h]

def Vertical (n d : ℕ) : Prop :=
  ∀ (I : Type) (U : Ultrafilter I) (v : I → Cyl n) (x : Space n) (b : ℂ),
    Tendsto v U (𝓝 (x,b)) → ∀ (g : Space n → ℂ) (f : Cyl n → ℂ),
      Regular g x → ¬ Null g x → Regular f (x,b) → jet d f (x,b) ≠ 0 →
        Resolved (n+1) U v (x,b) (fun y => g y.1 * f y)

theorem resolution_of_vertical (h : ∀ d, Vertical n d) : Resolution (n+1) := by
  intro I U v x hv f hf hn
  let p := splitL n x
  let A : Passage U v x p :=
    Passage.inverse hv (a := joinL n) (b := splitL n) (join_split x)
      split_join join_split (splitL n).continuous (.linear _ _)
  let G := fun t => f (A.π t)
  have hG : Regular G p := A.pull hf
  obtain ⟨z,hz,hg⟩ := exists_direction hG (A.nonzero hf hn)
  let B : Passage U A.seq p ((0,0) : Cyl n) :=
    Passage.inverse A.tends (a := shear p z) (b := unshear p z)
      (by simp [shear]) (shear_left hz) (shear_right hz)
      (by unfold unshear; fun_prop) ((shear_poly _ _).regular _)
  let F := fun y => G (B.π y)
  have hF : Regular F (0,0) := B.pull hG
  have hnF : ¬ Null (fun t => F (0,t)) 0 := by
    change ¬ Null (fun t => G (shear p z (0,t))) 0
    simpa [shear,show ((0,0) : Cyl n) = 0 from rfl] using hg
  obtain ⟨d,hd⟩ := exists_jet hF.analytic hnF
  have he := h d I U B.seq 0 0 B.tends (fun _ => 1) F (.const _ _) (nonzero_of_value one_ne_zero) hF hd
  simp only [one_mul] at he
  exact A.resolve (B.resolve he)

end Direction

end
end SharpPeriods.Alteration
