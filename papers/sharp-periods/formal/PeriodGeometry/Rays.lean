module

public import PeriodGeometry.Directions
public import PeriodGeometry.Cover
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Radial segments in each variable of the logarithmic cover

For outer radius greater than one every coordinate can be
moved to zero along its straight segment. The other coordinates
are parameters.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set

namespace SharpPeriods.Horizontal

variable {n s : ℕ} {R : ℝ} (j : Fin n) (x : Space n)

def ray (u : ℂ) : Space n := Function.update x j (u*x j)

theorem ray_eval (u : ℂ) : ray j x u j = u*x j := Function.update_self _ _ _

theorem ray_off (u : ℂ) {i : Fin n} (h : i ≠ j) : ray j x u i = x i :=
  Function.update_of_ne h _ _

@[simp] theorem ray_one : ray j x 1 = x := by simp [ray]

@[simp] theorem ray_ray (u v : ℂ) : ray j (ray j x u) v = ray j x (v*u) := by
  simp [ray,mul_assoc,Function.update_idem]

theorem ray_analytic (u : ℂ) :
    AnalyticAt ℂ (fun p : Space n × ℂ => ray j p.1 p.2) (x,u) := by
  apply AnalyticAt.pi
  intro k
  by_cases h : k = j
  · subst k
    simp only [ray_eval]
    exact analyticAt_snd.mul ((proj_analytic j x).comp (x := (x,u)) analyticAt_fst)
  · simp only [ray_off _ _ _ h]
    exact (proj_analytic k x).comp (x := (x,u)) analyticAt_fst

theorem ray_fixed (u : ℂ) : AnalyticAt ℂ (fun y => ray j y u) x :=
  (ray_analytic j x u).comp (f := fun y => (y,u)) (analyticAt_id.prod analyticAt_const)

theorem ray_continuous : Continuous (fun p : Space n × ℝ => ray j p.1 p.2) := by
  unfold ray
  fun_prop

theorem path_continuous : Continuous (fun t : ℝ => ray j x t) :=
  (ray_continuous j).comp (continuous_const.prodMk continuous_id)

theorem path_deriv {t : ℝ} {f : Space n → ℂ} (hf : DifferentiableAt ℂ f (ray j x t)) :
    HasDerivAt (fun u : ℝ => f (ray j x u)) (direction j f (ray j x t) * x j) t := by
  have h := slice_deriv hf j
  simp only [ray,Function.update_self,Function.update_idem] at h
  have he := h.comp (h := fun u => u*x j) (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const (x j))
  simpa only [one_mul,Function.comp_def,ray] using he.comp_ofReal

def Stable (U : Set (Space n)) :=
  ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ray j x t ∈ U

open Boxes.Cover

theorem domain_stable (hR : 1 < R) : Stable j (domain n s R) := by
  intro x hx t ht k
  by_cases he : k = j
  · subst k
    have h : ‖proj s x j‖ < R := hx j
    by_cases hj : j.val < s
    · simp only [proj,hj,↓reduceIte,ray_eval,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero] at h ⊢
      rcases le_total 0 (x j).re with ha | ha
      · exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left ha ht.2)).trans_lt h
      · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 ha)).trans_lt hR
    · simp only [proj,hj,↓reduceIte,ray_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg ht.1] at h ⊢
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt h
  · simpa only [proj,ray_off _ _ _ he] using hx k

variable {j x} {U : Set (Space n)}

theorem Stable.zero (h : Stable j U) (hx : x ∈ U) : ray j x 0 ∈ U := by
  simpa only [Complex.ofReal_zero] using h x hx 0 ⟨le_rfl,zero_le_one⟩

theorem Stable.path {f : Space n → ℂ} (h : Stable j U) (hf : AnalyticOnNhd ℂ f U) (hx : x ∈ U) :
    ContinuousOn (fun t : ℝ => f (ray j x t)) (Icc 0 1) :=
  fun t ht => ((hf _ (h x hx t ht)).continuousAt.comp (f := fun t : ℝ => ray j x t) (path_continuous j x).continuousAt).continuousWithinAt

/-- A property preserved by adjoining one variable propagates
from the origin to the whole domain. -/
theorem origin_induction (hs : ∀ i, Stable i U) {P : Space n → Prop} (h₀ : P 0)
    (hP : ∀ x ∈ U, ∀ i, P (ray i x 0) → P x) : ∀ x ∈ U, P x := by
  suffices h : ∀ S : Finset (Fin n), ∀ x ∈ U, (∀ i, i ∉ S → x i = 0) → P x from
    fun x hx => h Finset.univ x hx (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hx
    have he : x = 0 := funext fun i => hx i (by simp)
    rwa [he]
  | insert i S _ ih =>
    intro x hx he
    refine hP x hx i (ih _ ((hs i).zero hx) fun k hk => ?_)
    by_cases h : k = i
    · subst k; simp [ray_eval]
    · rw [ray_off _ _ _ h]
      exact he k (by simp [h,hk])

end SharpPeriods.Horizontal