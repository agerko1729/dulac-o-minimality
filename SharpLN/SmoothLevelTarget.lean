module

public import SharpLN.SmoothInverse
public import SharpLN.ConeBranch

@[expose] public section

/-!
# Smooth inverse coordinates in the target of a nonlinear map

The augmented level and target equations give coordinates
of the ambient space. Holding the regular equations fixed
at zero gives a smooth target chart for the piece.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent Degree
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m k r : ℕ} {S : Set (E m)} (g : S → E k) (x : S)
  (f : E m → Space r) (G : E m → E k)

structure LevelTarget extends TargetChart g x where
  center : inv (g x) = x
  smooth : ContDiffAt ℝ ∞ (Subtype.val ∘ inv) (g x)
  ker : ∀ w, fderiv ℝ f x.val (fderiv ℝ (Subtype.val ∘ inv) (g x) w) = 0
  project : ∀ w, fderiv ℝ G x.val (fderiv ℝ (Subtype.val ∘ inv) (g x) w) = w
  lift : ∀ v, fderiv ℝ f x.val v = 0 → fderiv ℝ (Subtype.val ∘ inv) (g x) (fderiv ℝ G x.val v) = v

theorem level_target (hf : ContDiffAt ℝ ∞ f x.val) (hG : ContDiffAt ℝ ∞ G x.val)
    (hz : ∀ u ∈ S, f u = 0) (hg : ∀ y, G y.val = g y) (hs : ∀ᶠ u in 𝓝 x.val, f u = 0 → u ∈ S)
    (hr : Bijective ((fderiv ℝ f x.val).prod (fderiv ℝ G x.val))) :
    Nonempty (LevelTarget g x f G) := by
  classical
  let F := fun u => (f u,G u)
  let e := ContinuousLinearEquiv.ofBijective ((fderiv ℝ f x.val).prod (fderiv ℝ G x.val))
    (LinearMap.ker_eq_bot.mpr hr.1) (LinearMap.range_eq_top.mpr hr.2)
  have hc : ContDiffAt ℝ ∞ F x.val := hf.prodMk hG
  have hd : HasFDerivAt F (e : E m →L[ℝ] Space r × E k) x.val :=
    (hf.differentiableAt (by simp)).hasFDerivAt.prodMk (hG.differentiableAt (by simp)).hasFDerivAt
  have hh := hc.hasStrictFDerivAt' hd (by simp)
  let J : E k →L[ℝ] Space r × E k := ContinuousLinearMap.inr ℝ _ _
  let T := hc.localInverse hd (by simp)
  let u := T ∘ J
  have he (y : S) : F y = J (g y) := by simp [F,hz _ y.prop,hg,J]
  have hu : u (g x) = x.val := by
    change T (J (g x)) = _
    rw [← he]
    exact hh.localInverse_apply_image
  have hdu : ContDiffAt ℝ ∞ u (g x) :=
    (he x ▸ hc.to_localInverse hd (by simp)).comp _ J.contDiff.contDiffAt
  have hFu : F ∘ u =ᶠ[𝓝 (g x)] J := by
    have h := hh.eventually_right_inverse
    rw [he] at h
    exact (J.continuous.tendsto _).eventually h
  have hm : ∀ᶠ y in 𝓝 (g x), u y ∈ S := by
    filter_upwards [hFu,(hu ▸ hdu.continuousAt.tendsto).eventually hs] with y hy hy'
    exact hy' (congrArg Prod.fst hy)
  let Q : E k → S := fun z => if h : u z ∈ S then ⟨u z,h⟩ else x
  have hQ (z) (h : u z ∈ S) : (Q z).val = u z := by simp [Q,h]
  have hq : Subtype.val ∘ Q =ᶠ[𝓝 (g x)] u := hm.mono fun z hz' => hQ z hz'
  have hq' : Q (g x) = x := Subtype.ext ((hQ _ hm.self_of_nhds).trans hu)
  have hq'' : ContDiffAt ℝ ∞ (Subtype.val ∘ Q) (g x) := hdu.congr_of_eventuallyEq hq
  have hT : Tendsto Q (𝓝 (g x)) (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    exact (hu ▸ hdu.continuousAt.tendsto).congr' hq.symm
  have hc' : ContinuousAt g x := by
    rw [show g = G ∘ Subtype.val from (funext hg).symm]
    exact hG.continuousAt.comp continuous_subtype_val.continuousAt
  have hr' : ∀ᶠ z in 𝓝 (g x), g (Q z) = z := by
    filter_upwards [hm,hFu] with z h₁ h₂
    rw [← hg,hQ _ h₁]
    exact congrArg Prod.snd h₂
  have hl : ∀ᶠ y in 𝓝 x, Q (g y) = y := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hh.eventually_left_inverse] with y hy
    have h' : u (g y) = y.val := by
      change T (J (g y)) = _
      rw [← he]
      exact hy
    exact Subtype.ext ((hQ _ (h'.symm ▸ y.prop)).trans h')
  let B := fderiv ℝ (Subtype.val ∘ Q) (g x)
  have hB (w) : e (B w) = J w := by
    have h := (hu.symm ▸ hd).comp _ (hdu.differentiableAt (by simp)).hasFDerivAt
    have h' := h.unique (J.hasFDerivAt.congr_of_eventuallyEq hFu)
    unfold B
    rw [hq.fderiv_eq]
    exact DFunLike.congr_fun h' w
  refine ⟨⟨⟨Q,hT,hc',hr',hl⟩,hq',hq'',fun w => congrArg Prod.fst (hB w),
    fun w => congrArg Prod.snd (hB w),fun v hv => ?_⟩⟩
  apply e.injective
  exact (hB _).trans (Prod.ext hv.symm rfl)

end
end SharpLN.SmoothSA
