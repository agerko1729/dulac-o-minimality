module

public import SharpLN.RaySide

/-!
# Matching a terminal ray to the cut on its parent

The determinant of the extended cut matrix is the product
of the parent determinant and the inward derivative.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Solution

open Set Filter Function
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {V : Params n →L[ℝ] E} {W : Params (n+1) →L[ℝ] E}
  {A : E → Params n} {B : E → Params (n+1)}
  {y : E} {t : Params n}
  (c : Solution A V y t) (d : Solution B W y (Fin.snoc t 0))

def cut (B : E → Params (n+1)) (z : E) := B (c.foot z) (Fin.last n)

theorem cut_smooth (hd : ContDiffAt ℝ 1 B (y - V t)) : ContDiffAt ℝ 1 (c.cut B) y :=
  (ContinuousLinearMap.proj (Fin.last n) : Params (n+1) →L[ℝ] ℝ).contDiff.contDiffAt.comp y
    ((c.foot_eq.symm ▸ hd).comp y c.foot_smooth)

theorem cut_diff (hd : ContDiffAt ℝ 1 B (y - V t)) (v : E) :
    fderiv ℝ (c.cut B) y v = fderiv ℝ B (y-V t) (v - V (fderiv ℝ c.inv y v)) (Fin.last n) := by
  have h := (ContinuousLinearMap.proj (Fin.last n) : Params (n+1) →L[ℝ] ℝ).hasFDerivAt.comp y
    ((c.foot_eq.symm ▸ (hd.differentiableAt one_ne_zero).hasFDerivAt).comp y c.foot_diff)
  have he := DFunLike.congr_fun h.fderiv v
  rw [c.foot_eq] at he
  exact he

theorem common_cut (hv : ∀ t, W (Fin.snoc t 0) = V t)
    (ha : ∀ᶠ z in 𝓝 (y-V t), Fin.init (B z) = A z) :
    ∀ᶠ z in 𝓝 y, d.height (Fin.last n) z = 0 → c.cut B z = 0 := by
  have ht : Tendsto (fun z => (z,Fin.init (d.inv z))) (𝓝 y) (𝓝 (y,t)) := by
    have hd : ContinuousAt (fun z => Fin.init (d.inv z)) y :=
      continuousAt_pi.mpr (fun i => (continuous_apply i.castSucc).continuousAt.comp d.smooth.continuousAt)
    exact tendsto_id.prodMk_nhds (by simpa [d.eq] using hd.tendsto)
  have hg := d.foot_smooth.continuousAt.tendsto
  rw [d.foot_eq,hv] at hg
  filter_upwards [ht.eventually c.left,d.right,hg.eventually ha] with z hz hd ha he
  have hs : Fin.snoc (Fin.init (d.inv z)) 0 = d.inv z := by
    simpa only [show d.inv z (Fin.last n) = 0 from he] using Fin.snoc_init_self (d.inv z)
  have hv' : W (d.inv z) = V (Fin.init (d.inv z)) := (congrArg W hs.symm).trans (hv _)
  have hh : A (d.foot z) = 0 := ha.symm.trans (congrArg Fin.init hd)
  have h : c.inv z = Fin.init (d.inv z) := hz (by rw [← hv']; exact hh)
  unfold cut foot
  rw [h,← hv',hd]
  rfl

theorem match_last {G a b : Set E}
    (hV : ∀ z, W (Fin.snoc z 0) = V z) (hA : ∀ᶠ z in 𝓝 (y-V t), Fin.init (B z) = A z)
    (ha : ∀ᶠ z in 𝓝[G] y, z ∈ a ↔ 0 < c.cut B z)
    (hb : ∀ᶠ z in 𝓝[G] y, d.height (Fin.last n) z ≠ 0 ∧ (z ∈ b ↔ 0 < d.height (Fin.last n) z))
    (hd : DifferentiableAt ℝ A (y-V t)) (hd' : ContDiffAt ℝ 1 B (y-V t))
    (hi : Injective ((fderiv ℝ A (y-V t)).comp V)) (hi' : Injective ((fderiv ℝ B (y-V t)).comp W)) :
    Matched G y a b (weight (fderiv ℝ A (y-V t)) V) (weight (fderiv ℝ B (y-V t)) W) := by
  let D := fderiv ℝ A (y - V t)
  let D' := fderiv ℝ B (y - V t)
  let J : Params (n+1) →L[ℝ] Params n := ContinuousLinearMap.pi (fun i => .proj i.castSucc)
  have hder (v : E) : Fin.init (D' v) = D v :=
    DFunLike.congr_fun ((J.hasFDerivAt.comp _ (hd'.differentiableAt one_ne_zero).hasFDerivAt).unique
      (hd.hasFDerivAt.congr_of_eventuallyEq hA)) v
  let v := W (axis (Fin.last n))
  let r := fderiv ℝ (c.cut B) y v
  let p := (cutMatrix D V).det
  let q := (cutMatrix D' W).det
  have hp : p ≠ 0 := nonzero _ _ hi
  have hq : q ≠ 0 := nonzero _ _ hi'
  have he : q = r * p := by
    unfold q p r
    rw [c.cut_diff hd']
    exact append_ray _ _ _ _ hder hV _ (c.differential hd v)
  have hr : r ≠ 0 := left_ne_zero_of_mul (he ▸ hq)
  have hv' : 0 < fderiv ℝ (d.height (Fin.last n)) y v := by
    have h₁ := d.height_axis (Fin.last n) (by rw [hV]; exact hd'.differentiableAt one_ne_zero)
      (by rw [hV]; exact hi')
    rw [h₁]
    norm_num
  apply Matched.symm
  refine match_derivative (d.height_smooth _) (c.cut_smooth hd') (by simp [height,d.eq])
    (c.common_cut d hV hA) hb ha hv' hr ?_
  change (-1)^n * polarity p = -(polarity r * ((-1)^(n+1) * polarity q))
  rw [he,polarity_mul hr hp,pow_succ]
  calc
    _ = (-1)^n * (polarity r * polarity r) * polarity p := by rw [polarity_sq,mul_one]
    _ = _ := by ring

end

end SharpLN.FiberDescent.Degree.Solution
