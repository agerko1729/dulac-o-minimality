module

public import SharpLN.OrdinaryCover
public import SharpLN.OrdinaryContact

@[expose] public section

/-!
# The factored endpoint differential in Euclidean coordinates

On a compact support the derivative of the return map is
the polynomial contact matrix followed by a uniformly small
perturbation of the identity in Euclidean norm.
-/

namespace SharpLN.Ordinary.LocalGraph

open FiberDescent Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

def verticalL : (J → ℝ) →L[ℝ] (I ⊕ J → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) ContinuousLinearMap.proj)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
@[simp] theorem verticalL_apply (w : J → ℝ) : verticalL (I := I) w = vertical w := by
  funext i
  cases i <;> rfl

def returnMap := intoE J ∘ H.endpoint T ∘ fromE (I ⊕ J)

def fiberD (z : SpaceE (I ⊕ J)) : SpaceE J →L[ℝ] SpaceE J :=
  (intoE J).comp ((fderiv ℝ (H.endpoint T) (fromE _ z)).comp (verticalL.comp (fromE J)))

omit [DecidableEq J] in
theorem return_smooth {z : SpaceE (I ⊕ J)} (hz : fromE _ z ∈ box a B T) :
    ContDiffAt ℝ ∞ (H.returnMap T) z :=
  (intoE J).contDiff.contDiffAt.comp z
    ((H.endpoint_smooth T hz).comp z (fromE (I ⊕ J)).contDiff.contDiffAt)

theorem return_deriv {z : SpaceE (I ⊕ J)} (hz : fromE _ z ∈ box a B T) (hf : H.Flat T (fromE _ z)) :
    HasStrictFDerivAt (H.returnMap T) ((H.fiberD T z).comp (evaluate H.bundle z)) z := by
  have hd := (intoE J).hasStrictFDerivAt.comp z (((H.endpoint_smooth T hz).hasStrictFDerivAt
    (by simp)).comp z (fromE (I ⊕ J)).hasStrictFDerivAt)
  have he : (intoE J).comp ((fderiv ℝ (H.endpoint T) (fromE _ z)).comp (fromE (I ⊕ J))) =
      (H.fiberD T z).comp (evaluate H.bundle z) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [fiberD, ContinuousLinearMap.comp_apply, H.bundle_eval, from_into, verticalL_apply]
    rw [H.endpoint_factor T hz hf (fromE _ v)]
  rwa [he] at hd

omit [DecidableEq J] in
theorem fiberD_close {z : SpaceE (I ⊕ J)} (hz : fromE _ z ∈ box a B T) (w : SpaceE J) :
    ‖H.fiberD T z w - w‖ ≤ (2*B / (T+1 : ℝ)) * ‖w‖ := by
  let u := fderiv ℝ (H.endpoint T) (fromE _ z) (vertical (fromE J w)) - fromE J w
  have he : H.fiberD T z w - w = intoE J u := by
    simp [u, fiberD, map_sub]
  have h : ‖u‖ ≤ 1 / (T+1 : ℝ) * ‖w‖ :=
    (H.endpoint_error T hz (fromE J w)).trans (mul_le_mul_of_nonneg_left (fromE_bound J w) (by positivity))
  rw [he]
  refine (intoE_bound J u).trans ?_
  calc
    _ ≤ 2*B * (1 / (T+1 : ℝ) * ‖w‖) := mul_le_mul (by exact_mod_cast H.dim_fiber) h
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end SharpLN.Ordinary.LocalGraph
