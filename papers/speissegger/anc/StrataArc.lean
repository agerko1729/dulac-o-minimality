module
public import StrataSphere
public import Speissegger.Example.Curve
public import Speissegger.Answer.Orientation

/-! # Tangent cells carry regular positively oriented local arcs -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Strata
open Question Orders
set_option autoImplicit false

variable {X : Space → Space} {H : Set Plane} {I : Set ℝ}

theorem field_cont (hx : AnalyticField X) : Continuous (planeField X) := by
  have h : Continuous (chartVelocity axis X) :=
    continuous_iff_continuousAt.mpr fun z => (hx.ambient.chart axis axis_mem z (mem_univ _)).continuousAt
  have he : planeField X = Question.flip ∘ chartVelocity axis X ∘ Question.flip := by
    funext z
    simp only [Function.comp_apply,chart_flip,Question.flip_flip]
  rw [he]
  exact flip.continuous.comp (h.comp flip.continuous)

theorem lift_derivative (hx : AnalyticField X) {η : ℝ → Plane} {t a : ℝ}
    (h : HasDerivAt η (a • planeField X (η t)) t) :
    HasDerivAt (liftPoint ∘ η) (a • X (liftPoint (η t))) t := by
  have he : a • planeField X (η t) = Sphere.velocity (η t) (a • X (liftPoint (η t))) := by
    rw [Example.velocity_smul,Example.ordinary_velocity]
  have ht : dot (liftPoint (η t)) (a • X (liftPoint (η t))) = 0 := by
    calc
      _ = a * dot (liftPoint (η t)) (X (liftPoint (η t))) := by dsimp [dot]; ring
      _ = 0 := by rw [hx.1 _ (lift_subset univ (mem_image_of_mem _ (mem_univ _))),mul_zero]
  exact Sphere.embed_deriv (h.congr_deriv he) ht

def localArc (X : Space → Space) (H : Set Plane) (z : Plane) :=
  ∃ γ : ℝ → Space, positiveTangent X (liftPoint '' H) (Icc 0 1) γ ∧ γ (1/2) = liftPoint z

theorem local_lift {η : ℝ → Plane} {r : ℝ → ℝ} {x : ℝ}
    (hx : AnalyticField X) (ho : IsOpen I) (hi : x ∈ I)
    (hr : ∀ t ∈ I, ContinuousAt r t ∧ r t ≠ 0 ∧ HasDerivAt η (r t • planeField X (η t)) t ∧
      planeField X (η t) ≠ 0 ∧ η t ∈ H) : localArc X H (η x) := by
  have kp : ∀ᶠ t in 𝓝 x, 0 < r x * r t :=
    continuousAt_const.eventually_lt (continuousAt_const.mul (hr _ hi).1)
      (mul_self_pos.mpr (hr _ hi).2.1)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (kp.and (ho.mem_nhds hi))
  let b := if 0 < r x then δ else -δ
  let u := fun s : ℝ => x + b*(s-1/2)
  have k (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < b * r (u t) ∧ u t ∈ I := by
    have hm : u t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,Real.dist_eq,_root_.abs_lt]
      dsimp [u,b]; split_ifs <;> constructor <;> nlinarith [ht.1,ht.2]
    obtain ⟨hp,hu⟩ := hd hm
    refine ⟨?_,hu⟩
    rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact mul_pos (by simpa [b,h₁] using hδ) h₂
    exact mul_pos_of_neg_of_neg (by simp [b,h₁.not_gt,hδ]) h₂
  have d (t : ℝ) : HasDerivAt u b t := by
    simpa only [u,mul_one] using ((((hasDerivAt_id' t).sub_const (1/2)).const_mul b).const_add x)
  let γ := liftPoint ∘ η ∘ u
  have ho' : oriented X (liftPoint '' H) (Icc 0 1) γ := by
    refine ⟨fun t => b * r (u t),fun t ht => ?_,?_⟩
    · exact (continuousAt_const.mul ((hr _ (k _ ht).2).1.comp (d t).continuousAt)).continuousWithinAt
    intro t ht
    obtain ⟨hp,hk⟩ := k _ ht
    obtain ⟨_,_,hder,hn,hm⟩ := hr _ hk
    have hd' := (hder.scomp t (d t)).congr_deriv (smul_smul b (r (u t)) _)
    exact ⟨hp,lift_derivative hx hd',(lift_regular hx _).mp hn,mem_image_of_mem _ hm⟩
  exact ⟨γ,ho'.positiveTangent hx (lift_subset H),by simp [γ,u]⟩

theorem local_vertical (hx : AnalyticField X) {a : ℝ} (ho : IsOpen I)
    (hn : ∀ z ∈ ({a} ×ˢ I : Set Plane), planeField X z ≠ 0)
    (hv : ∀ y ∈ I, (planeField X (a,y)).1 = 0) {y : ℝ} (hy : y ∈ I) :
    localArc X ({a} ×ˢ I) (a,y) := by
  let η := fun t : ℝ => (a,t)
  let w := planeField X ∘ η
  refine local_lift (η := η) (r := fun t => (w t).2⁻¹) hx ho hy ?_
  intro t ht
  have he : (w t).1 = 0 := hv _ ht
  have hn' := hn (a,t) ⟨rfl,ht⟩
  have hs : (w t).2 ≠ 0 := fun h => hn' (Prod.ext he h)
  have hd : HasDerivAt η (0,1) t := (hasDerivAt_const t a).prodMk (hasDerivAt_id' t)
  have hc : ContinuousAt w t := (field_cont hx).continuousAt.comp hd.continuousAt
  have h : (0,1) = (w t).2⁻¹ • w t := by
    apply Prod.ext
    · change 0 = (w t).2⁻¹ * (w t).1; rw [he,mul_zero]
    · exact (inv_mul_cancel₀ hs).symm
  exact ⟨hc.snd.inv₀ hs,inv_ne_zero hs,hd.congr_deriv h,hn',rfl,ht⟩

theorem local_graph (hx : AnalyticField X) {f : ℝ → ℝ} (ho : IsOpen I) (hf : COne f I)
    (hn : ∀ z ∈ graph I f, planeField X z ≠ 0)
    (hv : ∀ y ∈ I, determinant (planeField X) f y = 0) {x : ℝ} (hi : x ∈ I) :
    localArc X (graph I f) (x,f x) := by
  let η := fun t : ℝ => (t,f t)
  let w := planeField X ∘ η
  refine local_lift (η := η) (r := fun t => (w t).1⁻¹) hx ho hi ?_
  intro t ht
  have he : (w t).2 = (w t).1 * deriv f t := (sub_eq_zero.mp (hv _ ht)).symm
  have hn' := hn (t,f t) ⟨ht,rfl⟩
  have hs : (w t).1 ≠ 0 := fun h => hn' (Prod.ext h (he.trans (by rw [h,zero_mul]; rfl)))
  have hd : HasDerivAt η (1,deriv f t) t := (hasDerivAt_id' t).prodMk (hf.1 _ ht).hasDerivAt
  have hc : ContinuousAt w t := (field_cont hx).continuousAt.comp hd.continuousAt
  have h : (1,deriv f t) = (w t).1⁻¹ • w t := by
    apply Prod.ext
    · exact (inv_mul_cancel₀ hs).symm
    · change deriv f t = (w t).1⁻¹ * (w t).2
      rw [he,← mul_assoc,inv_mul_cancel₀ hs,one_mul]
  exact ⟨hc.fst.inv₀ hs,inv_ne_zero hs,hd.congr_deriv h,hn',ht,rfl⟩

end Speissegger.Strata
