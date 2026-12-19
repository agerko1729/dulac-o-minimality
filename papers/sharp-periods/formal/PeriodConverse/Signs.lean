module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PeriodConverse.Primitive

@[expose] public section

/-!
# Recovering the exact volume of each fiber in the simplex
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The bounded regularizations converge even at zeros of a test
-/

section Signs

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial

def signal (x : ℝ) := x / |x|

theorem signal_pos {x : ℝ} (h : 0 < x) : signal x = 1 := by rw [signal,abs_of_pos h,div_self h.ne']

theorem signal_neg {x : ℝ} (h : x < 0) : signal x = -1 := by rw [signal,abs_of_neg h,div_neg,div_self h.ne]

theorem signal_zero : signal 0 = 0 := by simp [signal]

theorem reg_bound (δ x : ℝ) : |reg δ x| ≤ 1 := by
  have he : |x| ≤ Real.sqrt (δ^2+x^2) := by
    rw [← Real.sqrt_sq_eq_abs x]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg δ))
  rw [reg,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ he (Real.sqrt_nonneg _)

theorem reg_limit (x : ℝ) : Tendsto (fun δ => reg δ x) (𝓝 0) (𝓝 (signal x)) := by
  by_cases hx : x = 0
  · simp only [hx,reg,zero_div,signal_zero]
    exact tendsto_const_nhds
  have he : Real.sqrt ((0 : ℝ)^2+x^2) = |x| := by rw [zero_pow (by decide),zero_add,Real.sqrt_sq_eq_abs]
  have hh : ContinuousAt (fun δ : ℝ => x / Real.sqrt (δ^2+x^2)) 0 :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp ((continuousAt_id.pow 2).add continuousAt_const))
      (he.symm ▸ abs_ne_zero.mpr hx)
  simpa only [reg,signal,he] using hh.tendsto

theorem reg_measurable (δ : ℝ) : Measurable (reg δ) :=
  measurable_id.div (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const _)))

variable {n k q : ℕ}

theorem bary_extra (x y : RealSpace n) (δ : ℝ) (i : Fin (n+1)) :
    bary ((1+δ) • x - δ • y) i = (1+δ)*bary x i - δ*bary y i := by
  induction i using Fin.cases with
  | zero =>
    simp only [bary,Fin.cons_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  | succ i => simp only [bary,Fin.cons_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem bary_positive {x : RealSpace n} (hx : x ∈ interior (simplex n)) (i : Fin (n+1)) :
    0 < bary x i := by
  have hp : ∃ y : RealSpace n, 0 < bary y i := by
    induction i using Fin.cases with
    | zero => exact ⟨0,by simp [bary]⟩
    | succ i => exact ⟨fun _ => 1,by simp [bary]⟩
  obtain ⟨y,hy⟩ := hp
  have hf : Continuous (fun δ : ℝ => (1+δ) • x - δ • y) := by fun_prop
  have ht : Tendsto (fun δ : ℝ => (1+δ) • x - δ • y) (𝓝[>] 0) (𝓝 x) := by
    simpa only [add_zero,one_smul,zero_smul,sub_zero] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨δ,hδ,he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have hz := ((bary_mem _).mpr he).1 i
  rw [bary_extra] at hz
  change 0 < δ at hδ
  exact pos_of_mul_pos_right ((mul_pos hδ hy).trans_le (sub_nonneg.mp hz)) (by linarith)

theorem damp_limit {x : RealSpace n} (hx : x ∈ interior (simplex n)) :
    Tendsto (fun δ => damp δ x) (𝓝 0) (𝓝 1) := by
  have h (i : Fin (n+1)) := reg_limit (Real.sqrt (bary x i))
  have hh (i : Fin (n+1)) := signal_pos (Real.sqrt_pos.mpr (bary_positive hx i))
  simpa only [damp,hh,Finset.prod_const_one] using tendsto_finsetProd Finset.univ (fun i _ => h i)

end Signs

/-!
## Polynomial expressions for Boolean combinations of strict tests
-/

section Boolean

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes
open scoped Classical

variable {n q d : ℕ} {Q : Set (RealSpace n)}

def values (p : Fin q → RPoly n) (x : RealSpace n) : RealSpace q := fun i => signal (eval x (p i))

def detector (i : Fin q) : RPoly q := (X i ^ 2 + X i) * C (1/2)

theorem detect (p : Fin q → RPoly n) (i : Fin q) (x : RealSpace n) :
    eval (values p x) (detector i) = if x ∈ strictTest (p i) then 1 else 0 := by
  simp only [detector,eval_mul,eval_pow,eval_add,eval_X,eval_C,values]
  rcases lt_trichotomy 0 (eval x (p i)) with h | h | h
  · rw [signal_pos h,ite_eq_left (show x ∈ strictTest (p i) from h)]
    norm_num
  · have hz : x ∉ strictTest (p i) := by simp [strictTest,← h]
    rw [ite_eq_right hz,← h,signal_zero]
    norm_num
  · rw [signal_neg h,ite_eq_right (show x ∉ strictTest (p i) from h.not_gt)]
    norm_num

theorem encode {s : Finset (RPoly n)} (h : Decides s Q) (p : Fin q → RPoly n)
    (hs : ∀ a ∈ s, ∃ i, p i = a) :
    ∃ H : RPoly q, ∀ x, eval (values p x) H = if x ∈ Q then 1 else 0 := by
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    rcases h.empty with rfl | rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨i,rfl⟩ := hs a (Finset.mem_insert_self ..)
    have hp := fun b (hb : b ∈ s) => hs b (Finset.mem_insert_of_mem hb)
    obtain ⟨A,hA⟩ := ih (saturation_decides s (Q ∩ strictTest (p i))) hp
    obtain ⟨B,hB⟩ := ih (saturation_decides s (Q \ strictTest (p i))) hp
    refine ⟨detector i*A + (1-detector i)*B,fun x => ?_⟩
    rw [h.split,eval_add,eval_mul,eval_mul,eval_sub,map_one,detect,hA,hB]
    by_cases hx : x ∈ strictTest (p i) <;> simp [hx]

theorem encode_signs (h : Signs Q d) :
    ∃ (q : ℕ) (p : Fin q → RPoly n) (H : RPoly q),
      ∀ x, eval (values p x) H = if x ∈ Q then 1 else 0 := by
  obtain ⟨s,hs,_⟩ := h
  let e := Fintype.equivFin ↥s
  let p : Fin (Fintype.card ↥s) → RPoly n := fun i => (e.symm i).val
  exact ⟨_,p,encode hs p (fun a ha => ⟨e ⟨a,ha⟩,by simp [p]⟩)⟩

end Boolean

/-!
## Recovering the exact volume of each fiber in the simplex
-/

section Limit

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles MvPolynomial Volumes
open scoped Classical

variable {n k q d : ℕ} {Q : Set (RealSpace (k+n))}

theorem bary_cont (n : ℕ) : Continuous (bary (n := n)) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simp only [bary,Fin.cons_zero]; fun_prop
  | succ i => simp only [bary,Fin.cons_succ]; exact continuous_apply i

theorem damp_measurable (n : ℕ) (δ : ℝ) : Measurable (damp (n := n) δ) :=
  Finset.measurable_prod _ fun i _ => (reg_measurable _).comp
    (Real.continuous_sqrt.comp ((continuous_apply i).comp (bary_cont n))).measurable

theorem damp_le (δ : ℝ) (x : RealSpace n) : |damp δ x| ≤ 1 := by
  rw [damp,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => reg_bound _ _)

variable (p : Fin q → RPoly (k+n)) (H : RPoly q) (t : RealSpace k)

theorem sample_measurable (δ : ℝ) : Measurable (sample p t δ) :=
  Measurable.of_eval fun i => (reg_measurable δ).comp ((continuous_eval (p i)).comp (continuous_fiber t)).measurable

theorem sample_limit (x : RealSpace n) :
    Tendsto (fun δ => sample p t δ x) (𝓝 0) (𝓝 (values p (Fin.append t x))) :=
  tendsto_pi_nhds.mpr fun _ => reg_limit _

theorem sample_mem (δ : ℝ) (x : RealSpace n) : sample p t δ x ∈ Icc (-1) 1 :=
  ⟨fun _ => (abs_le.mp (reg_bound _ _)).1,fun _ => (abs_le.mp (reg_bound _ _)).2⟩

theorem moment_limit :
    Tendsto (fun δ => moment p H (Fin.snoc t δ)) (𝓝 0)
      (𝓝 (∫ x in simplex n, eval (values p (Fin.append t x)) H)) := by
  let _ : IsFiniteMeasure (volume.restrict (simplex n)) :=
    isFiniteMeasure_restrict.mpr (compact_simplex n).measure_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1 : RealSpace q)) (b := 1)).exists_bound_of_continuousOn
    (continuous_eval H).continuousOn
  simp only [moment,Fin.init_snoc,Fin.snoc_last]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun δ => ((damp_measurable n δ).mul
      ((continuous_eval H).measurable.comp (sample_measurable p t δ))).aestronglyMeasurable
  · refine ⟨C,Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_⟩
    rw [norm_mul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le δ x)).trans (hC _ (sample_mem p t δ x))
  · rw [← Measure.restrict_congr_set (interior_simplex_ae n)]
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    simpa only [one_mul,Function.comp_apply] using
      (damp_limit hx).mul (((continuous_eval H).tendsto _).comp (sample_limit p t x))

def clipped (Q : Set (RealSpace (k+n))) (t : RealSpace k) := simplex n ∩ Fin.append t ⁻¹' Q

theorem limit_volume (h : Signs Q d) :
    ∃ (q : ℕ) (p : Fin q → RPoly (k+n)) (H : RPoly q), ∀ t,
      Tendsto (fun δ => moment p H (Fin.snoc t δ)) (𝓝[>] 0) (𝓝 (realVolume (clipped Q) t)) := by
  obtain ⟨q,p,H,hH⟩ := encode_signs h
  refine ⟨q,p,H,fun t => ?_⟩
  have he : (fun x => eval (values p (Fin.append t x)) H) = (Fin.append t ⁻¹' Q).indicator (fun _ => (1 : ℝ)) := by
    funext x
    rw [hH,indicator_apply]
    rfl
  have ht := moment_limit p H t
  rw [he,setIntegral_indicator (h.measurable.preimage (continuous_fiber t).measurable),setIntegral_const] at ht
  simp only [smul_eq_mul,mul_one,Measure.real] at ht
  exact ht.mono_left nhdsWithin_le_nhds

end Limit

end
end SharpPeriods.Converse
