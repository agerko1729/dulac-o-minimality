module

public import PeriodGeometry.Connection
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Uniqueness on a real box

A holomorphic function on a complex polydisc is determined
by its values on the real box. For a linear ODE on a real
segment the same factorial estimate as in complex Picard
iteration gives uniqueness.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix Filter MeasureTheory SharpLN.LN SharpPeriods.Boxes SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal.Interior

variable {n r : ℕ} {R : ℝ}

def box (n : ℕ) (R : ℝ) := liftReal ⁻¹' polydisc n R

theorem box_open : IsOpen (box n R) :=
  Cover.disc_open.preimage (continuous_pi fun _ => Complex.continuous_ofReal.comp (continuous_apply _))

theorem lift_update (x : RealSpace n) (i : Fin n) (t : ℝ) :
    liftReal (Function.update x i t) = Function.update (liftReal x) i (t : ℂ) := by
  funext k
  by_cases h : k = i <;> simp [h,liftReal]

theorem update_hol (x : Space n) (i : Fin n) (w : ℂ) :
    AnalyticAt ℂ (Function.update x i) w := by
  apply AnalyticAt.pi
  intro k
  by_cases h : k = i
  · simp only [h,Function.update_self]; exact analyticAt_id
  · simp only [Function.update_of_ne h]; exact analyticAt_const

theorem update_mem {x : Space n} (hx : x ∈ polydisc n R) (i : Fin n) {t : ℂ} (ht : ‖t‖ < R) :
    Function.update x i t ∈ polydisc n R := by
  intro k
  by_cases h : k = i
  · simpa [h] using ht
  · simpa [h] using hx k

theorem stable (i : Fin n) : Stable i (polydisc n R) := by
  intro x hx t ht
  apply update_mem hx i
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hx i)

theorem disc_identity (hR : 0 < R) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hz : ∀ t ∈ Ioo (0 : ℝ) R, f t = 0) : EqOn f 0 (ball 0 R) := by
  refine hf.eqOn_zero_of_preconnected_of_mem_closure (convex_ball _ _).isPreconnected (mem_ball_self hR) ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hR hε)
  refine ⟨(t : ℂ),⟨hz _ ⟨ht,ht'.trans_le (min_le_left _ _)⟩,by simpa using ht.ne'⟩,?_⟩
  simpa [abs_of_pos ht] using ht'.trans_le (min_le_right _ _)

theorem identity (hR : 0 < R) {f : Space n → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc n R))
    (hz : ∀ x ∈ box n R, f (liftReal x) = 0) : EqOn f 0 (polydisc n R) := by
  suffices h : ∀ S : Finset (Fin n), ∀ z ∈ polydisc n R, (∀ i, i ∉ S → (z i).im = 0) → f z = 0 from
    fun z hh => h Finset.univ z hh (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hh h
    let x := fun i => (z i).re
    have he : liftReal x = z := by
      funext i
      exact Complex.ext rfl (h i (by simp)).symm
    rw [← he] at hh ⊢
    exact hz x hh
  | insert i S _ ih =>
    intro z hh h
    let g := fun w => f (Function.update z i w)
    have hg : AnalyticOnNhd ℂ g (ball 0 R) := fun w hw =>
      (hf _ (update_mem hh i (by simpa using hw))).comp (update_hol z i w)
    have he : ∀ t ∈ Ioo (0 : ℝ) R, g t = 0 := by
      intro t ht
      refine ih _ (update_mem hh i (by simpa [abs_of_pos ht.1] using ht.2)) fun k hk => ?_
      by_cases e : k = i
      · simp [e]
      · rw [Function.update_of_ne e]
        exact h k (by simp [hk,e])
    simpa [g] using disc_identity hR hg he (show z i ∈ ball 0 R by simpa using hh i)

theorem real_slice {x : RealSpace n} {f : Space n → ℂ} (hf : DifferentiableAt ℂ f (liftReal x)) (i : Fin n) :
    HasDerivAt (fun t : ℝ => f (liftReal (Function.update x i t))) (direction i f (liftReal x)) (x i) := by
  have h := slice_deriv hf i
  change HasDerivAt _ _ ((x i : ℝ) : ℂ) at h
  simpa only [lift_update] using h.comp_ofReal

theorem segment_zero {A : ℝ → Mat r} {X : ℝ → Vector r}
    (hc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 1))
    (he : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, HasDerivAt (fun u => X u i) ((A t *ᵥ X t) i) t)
    (h₀ : X 0 = 0) : X 1 = 0 := by
  have hx i : ContinuousOn (fun t => X t i) (Icc 0 1) :=
    fun t ht => (he t ht i).continuousAt.continuousWithinAt
  have hg i : ContinuousOn (fun t => (A t *ᵥ X t) i) (Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun j _ => (hc i j).mul (hx j)
  obtain ⟨B,hB,hb⟩ := compact_bound isCompact_Icc (fun q : Fin r × Fin r => hc q.1 q.2)
  obtain ⟨V,_,hv⟩ := compact_bound isCompact_Icc hx
  have hi (t) (ht : t ∈ Icc (0 : ℝ) 1) (i) : X t i = ∫ u in 0..t, (A u *ᵥ X u) i := by
    have h : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun u hu => he u (h (by rwa [uIcc_of_le ht.1] at hu)) i)
      (((hg i).mono h).intervalIntegrable_of_Icc ht.1)
    simpa only [h₀,Pi.zero_apply,sub_zero] using hh.symm
  have h := successive_bound (X := fun _ => X) hB (fun t ht i j => hb t ht (i,j)) hv (fun _ => hi)
  funext i
  have hn (k) : ‖X 1 i‖ ≤ weight (r*B) V k := by simpa using h k 1 ⟨zero_le_one,le_rfl⟩ i
  have hz := ge_of_tendsto (summable_weight (r*B) V).tendsto_atTop_zero (Eventually.of_forall hn)
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

end SharpPeriods.Horizontal.Interior

end

/-!
## Complex continuation of existing real solutions

Integrate one complex coordinate at a time, matching the
given solution on successively larger real slices. The final
holomorphic continuation solves every equation by the
identity principle. The coefficients need not be flat.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Matrix Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal.Interior

variable {n r : ℕ} {R : ℝ}

def Solves (W : Set (RealSpace n)) (A : Fin n → Space n → Mat r) (X : RealSpace n → Vector r) : Prop :=
  ∀ x ∈ W, ∀ j i, HasDerivAt (fun t : ℝ => X (Function.update x j t) i)
    ((A j (liftReal x) *ᵥ X x) i) (x j)

variable {A : Fin n → Space n → Mat r} {X : RealSpace n → Vector r} {Y : Space n → Vector r}

def realRay (j : Fin n) (x : RealSpace n) (t : ℝ) := Function.update x j (t*x j)

theorem lift_ray (j : Fin n) (x : RealSpace n) (t : ℝ) :
    liftReal (realRay j x t) = ray j (liftReal x) t := by
  simp only [realRay,lift_update,Complex.ofReal_mul,ray,liftReal]

theorem realRay_mem (j : Fin n) {x : RealSpace n} (hx : x ∈ box n R) {t : ℝ} (ht : t ∈ Icc 0 1) :
    realRay j x t ∈ box n R := by
  change liftReal (realRay j x t) ∈ polydisc n R
  rw [lift_ray]
  exact stable j _ hx t ht

theorem Solves.path (h : Solves (box n R) A X) (j : Fin n) {x : RealSpace n}
    (hx : x ∈ box n R) {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin r) :
    HasDerivAt (fun u => X (realRay j x u) i)
      ((lineMatrix j (A j) (liftReal x) t *ᵥ X (realRay j x t)) i) t := by
  have he := h _ (realRay_mem j hx ht) j i
  rw [lift_ray] at he
  simp only [realRay,Function.update_self,Function.update_idem] at he
  have hh := he.scomp t ((hasDerivAt_id' t).mul_const (x j))
  simpa only [Function.comp_def,one_mul,realRay,lineMatrix,smul_mulVec,Pi.smul_apply,smul_eq_mul,
    liftReal,Complex.real_smul] using hh

theorem Solves.agree (h : Solves (box n R) A X) {j : Fin n} (ha : HolMat (A j) (polydisc n R))
    (hy : HolVec Y (polydisc n R)) (he : Equation (polydisc n R) j (A j) Y)
    {x : RealSpace n} (hx : x ∈ box n R) (h₀ : Y (liftReal (realRay j x 0)) = X (realRay j x 0)) :
    Y (liftReal x) = X x := by
  let C := lineMatrix j (A j) (liftReal x)
  let Z := fun t : ℝ => Y (ray j (liftReal x) t) - X (realRay j x t)
  have hc a b : ContinuousOn (fun t => C t a b) (Icc 0 1) :=
    continuousOn_const.mul ((stable j).path (ha a b) hx)
  have hz : Z 0 = 0 := by unfold Z; rw [← lift_ray,h₀,sub_self]
  have hd t (ht : t ∈ Icc (0 : ℝ) 1) i :
      HasDerivAt (fun u => Z u i) ((C t *ᵥ Z t) i) t := by
    have hm := stable j (liftReal x) hx t ht
    have hi := path_deriv j (liftReal x) (hy i _ hm).differentiableAt
    have hh := congrFun (he _ hm) i
    unfold dv at hh
    rw [hh,mul_comm] at hi
    have hv : HasDerivAt (fun u : ℝ => Y (ray j (liftReal x) u) i)
        ((C t *ᵥ Y (ray j (liftReal x) t)) i) t := by
      simpa only [C,lineMatrix,smul_mulVec,Pi.smul_apply,smul_eq_mul] using hi
    simpa only [Z,mulVec_sub,Pi.sub_apply] using hv.fun_sub (h.path j hx ht i)
  have hh := segment_zero hc hd hz
  simpa [Z,realRay,sub_eq_zero] using hh

theorem Solves.matching (h : Solves (box n R) A X) (ha : ∀ i, HolMat (A i) (polydisc n R)) :
    ∃ Y, HolVec Y (polydisc n R) ∧ ∀ x ∈ box n R, Y (liftReal x) = X x := by
  suffices hh : ∀ S : Finset (Fin n), ∃ Y, HolVec Y (polydisc n R) ∧
      ∀ x ∈ box n R, (∀ i, i ∉ S → x i = 0) → Y (liftReal x) = X x by
    obtain ⟨Y,hy,he⟩ := hh Finset.univ
    exact ⟨Y,hy,fun x hx => he x hx (by simp)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => X 0,fun _ _ _ => analyticAt_const,fun x _ he => ?_⟩
    have hx : x = 0 := funext fun i => he i (by simp)
    rw [hx]
  | insert j S _ ih =>
    obtain ⟨Y,hy,hm⟩ := ih
    obtain ⟨Z,hz,he,hh⟩ := solve_axis Cover.disc_open (stable j) (ha j) hy
    refine ⟨Z,hz,fun x hx hsub => h.agree (ha j) hz he hx ?_⟩
    have ht := realRay_mem j hx (show (0 : ℝ) ∈ Icc 0 1 by simp)
    rw [hh _ ht (by simp [liftReal,realRay])]
    refine hm _ ht fun i hi => ?_
    by_cases h : i = j
    · simp [h,realRay]
    · simpa [h,realRay] using hsub i (by simp [hi,h])

theorem Solves.extension (h : Solves (box n R) A X) (hR : 0 < R)
    (ha : ∀ i, HolMat (A i) (polydisc n R)) :
    ∃ Y, Section (polydisc n R) A Y ∧ ∀ x ∈ box n R, Y (liftReal x) = X x := by
  obtain ⟨Y,hy,he⟩ := h.matching ha
  refine ⟨Y,⟨hy,fun j z hz => ?_⟩,he⟩
  funext i
  let f := fun z => direction j (fun w => Y w i) z - (A j z *ᵥ Y z) i
  have hf : AnalyticOnNhd ℂ f (polydisc n R) :=
    fun y hh => (direction_analytic (hy i _ hh) j).sub ((ha j).act hy i _ hh)
  have hh x (hx : x ∈ box n R) : f (liftReal x) = 0 := by
    have hb : Function.update x j (x j) ∈ box n R := by simpa using hx
    have hm : (fun t => Y (liftReal (Function.update x j t)) i) =ᶠ[𝓝 (x j)]
        (fun t => X (Function.update x j t) i) :=
      ((hasDerivAt_update x j (x j)).continuousAt.eventually (box_open.eventually_mem hb)).mono
        (fun _ ht => congrFun (he _ ht) i)
    have hd := (real_slice (hy i _ hx).differentiableAt j).unique ((h x hx j i).congr_of_eventuallyEq hm)
    unfold f
    rw [he _ hx,hd,sub_self]
  exact sub_eq_zero.mp (identity hR hf hh hz)

end SharpPeriods.Horizontal.Interior