module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inverse coordinates for a cone over a regular face

Work in local target coordinates on the top piece. Its active
cuts are a smooth vector-valued function. Nondegeneracy
means that the cut matrix on the rays is invertible.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function
open scoped Topology

noncomputable section

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

structure Solution (A : E → T) (V : T →L[ℝ] E) (y : E) (t : T) where
  inv : E → T
  eq : inv y = t
  smooth : ContDiffAt ℝ 1 inv y
  right : ∀ᶠ z in 𝓝 y, A (z - V (inv z)) = 0
  left : ∀ᶠ p in 𝓝 (y,t), A (p.1 - V p.2) = 0 → inv p.1 = p.2

variable {A : E → T} {V : T →L[ℝ] E} {y : E} {t : T}

theorem solve [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    (hd : ContDiffAt ℝ 1 A (y - V t)) (hz : A (y - V t) = 0)
    (hi : Injective ((fderiv ℝ A (y - V t)).comp V)) : Nonempty (Solution A V y t) := by
  let U := ContinuousLinearMap.fst ℝ E T - V.comp (ContinuousLinearMap.snd ℝ E T)
  change ContDiffAt ℝ 1 A (U (y,t)) at hd
  let F := A ∘ U
  have hf : ContDiffAt ℝ 1 F (y,t) := hd.comp _ U.contDiff.contDiffAt
  let M := (fderiv ℝ F (y,t)).comp (ContinuousLinearMap.inr ℝ E T)
  have he (v : T) : M v = -((fderiv ℝ A (y - V t)).comp V) v := by
    unfold M F
    rw [((hd.differentiableAt one_ne_zero).hasFDerivAt.comp (y,t) U.hasFDerivAt).fderiv]
    simp [U]
  have hmi : Injective M := fun u v h => hi (neg_injective ((he u).symm.trans (h.trans (he v))))
  have hms := LinearMap.surjective_of_injective (f := M.toLinearMap) hmi
  have hm : M.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective M
    (LinearMap.ker_eq_bot.mpr hmi) (LinearMap.range_eq_top.mpr hms), rfl⟩
  refine ⟨⟨hf.implicitFunction one_ne_zero hm,hf.implicitFunction_apply_self one_ne_zero hm,
    hf.contDiffAt_implicitFunction one_ne_zero hm,?_,?_⟩⟩
  · exact (hf.eventually_apply_implicitFunction one_ne_zero hm).mono (fun z h => h.trans hz)
  · exact (hf.eventually_apply_eq_iff_implicitFunction one_ne_zero hm).mono
      (fun p h hp => h.mp (hp.trans hz.symm))

namespace Solution

variable (c : Solution A V y t)

def foot (z : E) := z - V (c.inv z)

theorem foot_eq : c.foot y = y - V t := by rw [foot, c.eq]

theorem foot_smooth : ContDiffAt ℝ 1 c.foot y :=
  contDiffAt_id.sub (V.contDiff.contDiffAt.comp y c.smooth)

theorem foot_diff : HasFDerivAt c.foot (ContinuousLinearMap.id ℝ E - V.comp (fderiv ℝ c.inv y)) y :=
  (hasFDerivAt_id y).sub (V.hasFDerivAt.comp y (c.smooth.differentiableAt one_ne_zero).hasFDerivAt)

theorem differential (h : DifferentiableAt ℝ A (y - V t)) (v : E) :
    fderiv ℝ A (y - V t) (V (fderiv ℝ c.inv y v)) = fderiv ℝ A (y - V t) v := by
  have hd := (c.foot_eq.symm ▸ h.hasFDerivAt).comp y c.foot_diff
  have he := DFunLike.congr_fun (hd.unique ((hasFDerivAt_const (0 : T) y).congr_of_eventuallyEq c.right)) v
  change fderiv ℝ A (c.foot y) (v - V (fderiv ℝ c.inv y v)) = 0 at he
  rw [c.foot_eq,map_sub,sub_eq_zero] at he
  exact he.symm

theorem rays (h : DifferentiableAt ℝ A (y - V t)) (hi : Injective ((fderiv ℝ A (y - V t)).comp V))
    (v : T) : fderiv ℝ c.inv y (V v) = v := hi (c.differential h (V v))

end Solution

end

end SharpLN.FiberDescent.Degree
