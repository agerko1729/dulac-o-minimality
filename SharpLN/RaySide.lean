module

public import SharpLN.ConeImplicit
public import SharpLN.CutMatrix
public import SharpLN.DegreeOrientation

/-!
# Paired flags that differ in a single intermediate ray

Deleting the zero ray identifies the common face locally.
Cramer's rule compares its transverse coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {V W : Params n →L[ℝ] E} {A B : E → Params n}
  {y : E} {t : Params n}

def weight {n : ℕ} (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E) : ℤ :=
  (-1)^n * polarity (cutMatrix A V).det

theorem weight_abs (A : E →L[ℝ] Params n) (V : Params n →L[ℝ] E) : |weight A V| = 1 := by
  simp only [weight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,polarity]
  split <;> simp

theorem punctured {i : Fin n} (he : ∀ j ≠ i, W (axis j) = V (axis j)) (ht : t i = 0) :
    W t = V t := by
  rw [← coords t, map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h,ht]
  · simp only [map_smul,he j h]

namespace Solution

variable (c : Solution A V y t) (d : Solution B W y t)

def height (i : Fin n) (z : E) := c.inv z i

theorem height_smooth (i : Fin n) : ContDiffAt ℝ 1 (c.height i) y :=
  (ContinuousLinearMap.proj i : Params n →L[ℝ] ℝ).contDiff.contDiffAt.comp y c.smooth

theorem height_diff (i : Fin n) (v : E) : fderiv ℝ (c.height i) y v = fderiv ℝ c.inv y v i :=
  DFunLike.congr_fun ((ContinuousLinearMap.proj i : Params n →L[ℝ] ℝ).hasFDerivAt.comp y
    (c.smooth.differentiableAt one_ne_zero).hasFDerivAt).fderiv v

theorem height_axis (i : Fin n) (hd : DifferentiableAt ℝ A (y - V t))
    (hi : Injective ((fderiv ℝ A (y - V t)).comp V)) :
    fderiv ℝ (c.height i) y (V (axis i)) = 1 := by
  rw [height_diff,c.rays hd hi]
  simp [axis]

theorem common_ray {i : Fin n} (he : ∀ j ≠ i, W (axis j) = V (axis j))
    (hA : ∀ᶠ z in 𝓝 (y - V t), A z = 0 → B z = 0) :
    ∀ᶠ z in 𝓝 y, c.height i z = 0 → d.height i z = 0 := by
  have ht : Tendsto (fun z => (z,c.inv z)) (𝓝 y) (𝓝 (y,t)) :=
    tendsto_id.prodMk_nhds (by simpa only [c.eq] using c.smooth.continuousAt.tendsto)
  filter_upwards [ht.eventually d.left,c.right,
    (c.foot_eq ▸ c.foot_smooth.continuousAt.tendsto).eventually hA] with z hz hc ha hi
  have hv : W (c.inv z) = V (c.inv z) := punctured he hi
  have hl : d.inv z = c.inv z := hz (by rw [hv]; exact ha hc)
  change d.inv z i = 0
  rwa [hl]

theorem match_ray {G a b : Set E} {i : Fin n} (ht : t i = 0)
    (hV : ∀ j ≠ i, W (axis j) = V (axis j)) (hA : ∀ᶠ z in 𝓝 (y - V t), A z = 0 → B z = 0)
    (ha : ∀ᶠ z in 𝓝[G] y, c.height i z ≠ 0 ∧ (z ∈ a ↔ 0 < c.height i z))
    (hb : ∀ᶠ z in 𝓝[G] y, z ∈ b ↔ 0 < d.height i z)
    (hd : DifferentiableAt ℝ A (y - V t)) (hd' : DifferentiableAt ℝ B (y - W t))
    (hi : Injective ((fderiv ℝ A (y - V t)).comp V)) (hi' : Injective ((fderiv ℝ B (y - W t)).comp W))
    (he : (cutMatrix (fderiv ℝ B (y-W t)) V).det = -(cutMatrix (fderiv ℝ A (y-V t)) V).det) :
    Matched G y a b (weight (fderiv ℝ A (y - V t)) V) (weight (fderiv ℝ B (y - W t)) W) := by
  let v := V (axis i)
  let r := fderiv ℝ (d.height i) y v
  let p := (cutMatrix (fderiv ℝ A (y - V t)) V).det
  let q := (cutMatrix (fderiv ℝ B (y - W t)) W).det
  have hp : p ≠ 0 := nonzero _ _ hi
  have hq : q ≠ 0 := nonzero _ _ hi'
  have h : -p = r*q := by
    unfold p q r
    rw [← he,height_diff]
    exact replace_ray _ W V i (fun j hj => (hV j hj).symm) _ (d.differential hd' v)
  have hr : r ≠ 0 := left_ne_zero_of_mul (h ▸ neg_ne_zero.mpr hp)
  have hsign : polarity q = -(polarity r * polarity p) := by
    have h := congrArg polarity h
    rw [polarity_neg hp,polarity_mul hr hq] at h
    rw [← mul_neg,h,← mul_assoc,polarity_sq,one_mul]
  refine match_derivative (c.height_smooth i) (d.height_smooth i) (by rw [height,c.eq,ht])
    (c.common_ray d hV hA) ha hb (v := v) (by rw [c.height_axis _ hd hi]; norm_num) hr ?_
  change (-1)^n * polarity q = -(polarity r * ((-1)^n * polarity p))
  rw [hsign,mul_neg,mul_left_comm]

end Solution

end

end SharpLN.FiberDescent.Degree
