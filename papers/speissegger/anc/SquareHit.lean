module
public import SquareStatement
public import SquareEnergy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DulacOmin.EndpointsTime

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

private def root (a : ℝ) := (1 - Real.sqrt (1-4*a)) / 2

private theorem f_root {a : ℝ} (ha : a ≤ 1/4) : f (root a) = a := by
  have he := Real.sq_sqrt (show 0 ≤ 1-4*a by linarith)
  unfold root f
  nlinarith

private theorem root_f {x : ℝ} (hx : x ≤ 1/2) : root (f x) = x := by
  have he : 1-4*f x = (1-2*x)^2 := by unfold f; ring
  unfold root
  rw [he,Real.sqrt_sq (by linarith)]
  ring

private theorem root_mono : Monotone root := by
  intro x y hxy
  have he := Real.sqrt_le_sqrt (show 1-4*y ≤ 1-4*x by linarith)
  unfold root
  linarith

private theorem f_le {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1/2) : f x ≤ f y := by
  unfold f
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-y by linarith)]

private theorem root_deriv {η : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt η v t) (hp : η t < 1/4) :
    HasDerivAt (root ∘ η) (v / Real.sqrt (1-4*η t)) t := by
  have hm : 1-4*η t ≠ 0 := ne_of_gt (by linarith)
  have h₁ := hasDerivAt_const t (1:ℝ)
  exact ((h₁.sub ((h₁.sub (h.const_mul 4)).sqrt hm)).div_const 2).congr_deriv (by dsimp; ring)

theorem reference_hit {b u : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/2)) (hu : u ∈ Ioo 0 b) :
    ReferenceHit b u := by
  have hb' : b < 1 := by linarith [hb.2]
  have hbp := fp ⟨hb.1,hb'⟩
  have hup := fp ⟨hu.1,hu.2.trans hb'⟩
  let T := b-u
  have hp : 0 < T := sub_pos.mpr hu.2
  let k := f u * f b
  let x := fun t : ℝ => t + u
  let a := fun t : ℝ => k / f (x t)
  let γ := fun t : ℝ => (x t, root (a t))
  let U := Icc u b ×ˢ Icc u b
  let v := fun t : ℝ => (velocity (γ t)).1
  have hx (t) (ht : t ∈ Icc 0 T) : x t ∈ Icc u b := by
    dsimp [x,T] at *
    constructor <;> linarith [ht.1,ht.2]
  have hxp (t) (ht : t ∈ Icc 0 T) := fp ⟨hu.1.trans_le (hx t ht).1, (hx t ht).2.trans_lt hb'⟩
  have ha (t) (ht : t ∈ Icc 0 T) : a t ∈ Icc (f u) (f b) := by
    refine ⟨(le_div_iff₀ (hxp t ht)).mpr ?_,(div_le_iff₀ (hxp t ht)).mpr ?_⟩
    · exact mul_le_mul_of_nonneg_left (f_le (hx t ht).2 hb.2.le) hup.le
    exact (mul_le_mul_of_nonneg_right (f_le (hx t ht).1 ((hx t ht).2.trans hb.2.le)) hbp.le).trans_eq (mul_comm ..)
  have hal (t) (ht : t ∈ Icc 0 T) : a t < 1/4 := by
    apply (ha t ht).2.trans_lt
    dsimp [f]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb.2)]
  have rf₁ := root_f (hu.2.trans hb.2).le
  have rf₂ := root_f hb.2.le
  have hm : MapsTo γ (Icc 0 T) U := by
    intro t ht
    exact ⟨hx t ht,rf₁.symm.trans_le (root_mono (ha t ht).1),(root_mono (ha t ht).2).trans_eq rf₂⟩
  have hv (t) (ht : t ∈ Icc 0 T) : 0 < v t := (velocity_pos hu.1 hb.2 (hm ht)).1
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt γ ((v t)⁻¹ • velocity (γ t)) t := by
    have xder : HasDerivAt x 1 t := (hasDerivAt_id' t).add_const u
    have ader : HasDerivAt a (-k*(1-2*x t)/(f (x t))^2) t :=
      ((hasDerivAt_const t k).div (fdb xder) (hxp t ht).ne').congr_deriv (by ring)
    have he : v t = f (x t) * Real.sqrt (1-4*a t) := by
      dsimp [v,γ,velocity,gradient,root]
      ring
    apply (xder.prodMk (root_deriv ader (hal t ht))).congr_deriv
    apply Prod.ext
    · exact (inv_mul_cancel₀ (hv t ht).ne').symm
    change -k*(1-2*x t)/(f (x t))^2 / Real.sqrt (1-4*a t) =
      (v t)⁻¹ * (-((1-2*x t)*f (root (a t))))
    rw [he,f_root (hal t ht).le]
    dsimp only [a]
    ring
  have hc : ContinuousOn (fun t => (v t)⁻¹) (Icc 0 T) := by
    have hf : Continuous (fun z : Plane => (velocity z).1) := by unfold velocity gradient f; fun_prop
    exact fun t ht => ((hf.continuousAt.comp (hd t ht).continuousAt).inv₀ (hv t ht).ne').continuousWithinAt
  have h₀ : γ 0 = (u,b) := by simp [γ,x,a,k,hup.ne',rf₂]
  have h₁ : γ T = (b,u) := by simp [γ,T,x,a,k,hbp.ne',rf₁]
  have hrun := DulacOmin.runs_of_speed hp hc (fun t ht => inv_pos.mpr (hv t ht)) hd hm
  rw [h₀,h₁] at hrun
  obtain ⟨S,η,hS,hs,he,hder⟩ := hrun
  have hw (t) (ht : t ∈ Icc 0 S) := velocity_pos hu.1 hb.2 (hder t ht).2
  have hmono : StrictMonoOn (fun t => (η t).1) (Icc 0 S) := by
    have dx (t) (ht : t ∈ Icc 0 S) : HasDerivAt (fun s => (η s).1) (velocity (η t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hder t ht).1
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (dx t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(dx t (interior_subset ht)).deriv]; exact (hw t (interior_subset ht)).1)
  have h₀' := (hw 0 (left_mem_Icc.mpr hS.le)).2
  have h₁' := (hw S (right_mem_Icc.mpr hS.le)).1
  rw [hs] at h₀'
  rw [he] at h₁'
  refine ⟨h₀',h₁',S,η,⟨hS,fun t ht => (hder t ht).1,?_,?_,fun t ht => (hder t ht).2⟩,hs,he⟩
  · exact fun t ht h => (hw t ht).1.ne' (congrArg Prod.fst h)
  intro t ht
  have key : (η t).1 < (η S).1 := hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hS.le) ht.2
  rwa [he] at key

end Speissegger.Square
