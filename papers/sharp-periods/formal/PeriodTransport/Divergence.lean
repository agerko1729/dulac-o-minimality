module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integration of divergence over a compact region

The integrand vanishes locally at the frontier. Extending by zero then
allows integration by parts in each coordinate on the ambient space.
-/

namespace SharpPeriods.Transport

open Filter Set MeasureTheory
open scoped Topology

set_option autoImplicit false

noncomputable section

abbrev Space (m : ℕ) := Fin m → ℝ
abbrev Labels (m q : ℕ) := Fin q → Space m → ℝ
abbrev Field (m : ℕ) := Labels m m

variable {m : ℕ} {K : Set (Space m)}

def dir (k : Fin m) (f : Space m → ℝ) (x : Space m) :=
  fderiv ℝ f x (Pi.single k 1)

def act (b : Field m) (f : Space m → ℝ) (x : Space m) :=
  fderiv ℝ f x (fun k => b k x)

def divg (b : Field m) (x : Space m) := ∑ k, dir k (b k) x

theorem act_sum (b : Field m) (f : Space m → ℝ) (x : Space m) :
    act b f x = ∑ k, b k x * dir k f x := by
  have he : (fun k => b k x) = ∑ k, b k x • (Pi.single k 1 : Space m) := by
    ext j
    simp [Pi.single_apply]
  unfold act dir
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem dir_continuous (k : Fin m) {f : Space m → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (dir k f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem act_continuous {b : Field m} {f : Space m → ℝ}
    (hb : ∀ k, Continuous (b k)) (hf : ContDiff ℝ 1 f) : Continuous (act b f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_pi hb)

theorem divg_continuous {b : Field m} (hb : ∀ k, ContDiff ℝ 1 (b k)) :
    Continuous (divg b) :=
  continuous_finsetSum _ fun k _ => dir_continuous k (hb k)

def Vanishes (K : Set (Space m)) (g : Space m → ℝ) : Prop :=
  ∀ x ∈ frontier K, ∀ᶠ y in 𝓝 x, g y = 0

theorem Vanishes.mul {g : Space m → ℝ} (hz : Vanishes K g) (f : Space m → ℝ) :
    Vanishes K (fun x => g x * f x) :=
  fun x hx => (hz x hx).mono fun _ h => by simp only [h,zero_mul]

theorem integral_dir (hK : IsCompact K) {g : Space m → ℝ}
    (hg : ContDiff ℝ 1 g) (hz : Vanishes K g) (k : Fin m) :
    ∫ x in K, dir k g x = 0 := by
  have hd (x : Space m) :
      DifferentiableAt ℝ (K.indicator g) x ∧ dir k (K.indicator g) x = K.indicator (dir k g) x := by
    by_cases hx : x ∈ K
    · have he : K.indicator g =ᶠ[𝓝 x] g := by
        by_cases hi : x ∈ interior K
        · filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
          exact indicator_of_mem hy g
        · filter_upwards [hz x ⟨subset_closure hx,hi⟩] with y hy
          by_cases h : y ∈ K <;> simp [h,hy]
      exact ⟨((hg.differentiable one_ne_zero x).congr_of_eventuallyEq he),
        by rw [indicator_of_mem hx]; unfold dir; rw [he.fderiv_eq]⟩
    · have he : K.indicator g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact indicator_of_notMem hy g
      exact ⟨(differentiableAt_const 0).congr_of_eventuallyEq he,
        by rw [indicator_of_notMem hx]; unfold dir; rw [he.fderiv_eq]; simp⟩
  have he : dir k (K.indicator g) = K.indicator (dir k g) := funext fun x => (hd x).2
  have hgI := (hg.continuous.continuousOn.integrableOn_compact hK (μ := volume)).integrable_indicator hK.measurableSet
  have hdI := ((dir_continuous k hg).continuousOn.integrableOn_compact hK (μ := volume)).integrable_indicator hK.measurableSet
  rw [← he] at hdI
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space m => (1 : ℝ)) (g := K.indicator g) (v := Pi.single k 1)
    (by simp) (by simp only [one_mul]; exact hdI) (by simpa using hgI)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hd x).1)
  rw [← integral_indicator hK.measurableSet,← he]
  simpa [dir] using h

theorem integral_divergence (hK : IsCompact K) {g : Space m → ℝ} {b : Field m}
    (hg : ContDiff ℝ 1 g) (hz : Vanishes K g) (hb : ∀ k, ContDiff ℝ 1 (b k)) :
    ∫ x in K, act b g x + g x * divg b x = 0 := by
  have he (x : Space m) :
      act b g x + g x * divg b x = ∑ k, dir k (fun y => g y * b k y) x := by
    rw [act_sum,divg,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold dir
    rw [fderiv_fun_mul (hg.differentiable one_ne_zero x) ((hb k).differentiable one_ne_zero x)]
    simp [add_comm]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun k _ => integral_dir hK (hg.mul (hb k)) (hz.mul _) k
  · exact fun k _ => (dir_continuous k (hg.mul (hb k))).continuousOn.integrableOn_compact hK

end
end SharpPeriods.Transport
