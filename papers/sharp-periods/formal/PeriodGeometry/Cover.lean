module

public import PeriodGeometry.Reflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import SharpLN.AnnularSlice

@[expose] public section

/-!
# Descending from logarithmic coordinates

The first `s` coordinates are on the logarithmic cover and the
others are unchanged. A function constant on fibers descends
holomorphically away from the axes, with its ordinary derivatives
transformed to the mixed derivatives of §3.1.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN
open scoped Topology

namespace SharpPeriods.Boxes.Cover

variable {n s : ℕ} {R : ℝ} {z w : Space n}

def regular (n s : ℕ) : Set (Space n) := {z | ∀ i, i.val < s → z i ≠ 0}

def proj (s : ℕ) (w : Space n) (i : Fin n) := if i.val < s then Complex.exp (w i) else w i

def principal (s : ℕ) (z : Space n) (i : Fin n) := if i.val < s then Complex.log (z i) else z i

def domain (n s : ℕ) (R : ℝ) : Set (Space n) := proj s ⁻¹' polydisc n R

theorem disc_open : IsOpen (polydisc n R) := by
  simp only [polydisc, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const

theorem regular_open : IsOpen (regular n s) := by
  simp only [regular, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_ne_fun (continuous_apply i) continuous_const

theorem proj_analytic (s : ℕ) (w : Space n) : AnalyticAt ℂ (proj s) w := by
  apply AnalyticAt.pi
  intro i
  have h : AnalyticAt ℂ (fun v : Space n => v i) w :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt w
  unfold proj
  split
  · exact h.cexp
  · exact h

theorem domain_open : IsOpen (domain n s R) :=
  disc_open.preimage (continuous_iff_continuousAt.mpr fun w => (proj_analytic s w).continuousAt)

theorem proj_regular (s : ℕ) (w : Space n) : proj s w ∈ regular n s :=
  fun i hi => by simp [proj, hi]

theorem proj_principal (h : z ∈ regular n s) : proj s (principal s z) = z := by
  funext i
  by_cases hi : i.val < s
  · simp only [proj, principal, hi, ↓reduceIte, Complex.exp_log (h i hi)]
  · simp only [proj, principal, hi, ↓reduceIte]

/-- An inverse branch on a neighborhood of any regular point,
even when that point is on the principal branch cut. -/
def localLog (s : ℕ) (z y : Space n) (i : Fin n) :=
  if i.val < s then Complex.log (z i) + Complex.log (y i / z i) else y i

theorem localLog_self (h : z ∈ regular n s) : localLog s z z = principal s z := by
  funext i
  by_cases hi : i.val < s
  · simp [localLog, principal, hi, h i hi]
  · simp [localLog, principal, hi]

theorem localLog_analytic (h : z ∈ regular n s) : AnalyticAt ℂ (localLog s z) z := by
  apply AnalyticAt.pi
  intro i
  have hi : AnalyticAt ℂ (fun v : Space n => v i) z :=
    (ContinuousLinearMap.proj (R := ℂ) i).analyticAt z
  unfold localLog
  split
  next e =>
    exact analyticAt_const.add (hi.div_const.clog (by simp [h i e]))
  next => exact hi

theorem proj_localLog (h : z ∈ regular n s) {y : Space n} (hy : y ∈ regular n s) :
    proj s (localLog s z y) = y := by
  funext i
  by_cases hi : i.val < s
  · simp only [proj, localLog, hi, ↓reduceIte, Complex.exp_add, Complex.exp_log (h i hi),
      Complex.exp_log (div_ne_zero (hy i hi) (h i hi))]
    exact mul_div_cancel₀ _ (h i hi)
  · simp only [proj, localLog, hi, ↓reduceIte]

def Invariant (s : ℕ) (R : ℝ) (f : Space n → ℂ) : Prop :=
  ∀ w ∈ domain n s R, ∀ w', proj s w' = proj s w → f w' = f w

/-- The application will make this zero extension continuous by
inserting a power of the product of the Euler coordinates. -/
def descend (s : ℕ) (f : Space n → ℂ) (z : Space n) : ℂ := by
  classical
  exact if z ∈ regular n s then f (principal s z) else 0

variable {f : Space n → ℂ}

theorem descend_proj (h : Invariant s R f) (hw : w ∈ domain n s R) :
    descend s f (proj s w) = f w := by
  rw [descend, ite_eq_left (proj_regular s w)]
  exact h w hw _ (proj_principal (proj_regular s w))

theorem descend_analytic (h : Invariant s R f) (ha : AnalyticOnNhd ℂ f (domain n s R))
    (hz : z ∈ polydisc n R) (he : z ∈ regular n s) : AnalyticAt ℂ (descend s f) z := by
  have hm : localLog s z z ∈ domain n s R := by simpa [domain, proj_localLog he he]
  refine ((ha _ hm).comp (localLog_analytic he)).congr ?_
  filter_upwards [disc_open.mem_nhds hz, regular_open.mem_nhds he] with y hy hr
  have hp := proj_localLog he hr
  have hl : localLog s z y ∈ domain n s R := by simpa [domain, hp]
  simpa only [Function.comp_apply, hp] using (descend_proj h hl).symm

theorem proj_update (s : ℕ) (w : Space n) (j : Fin n) (t : ℂ) :
    proj s (Function.update w j t) =
      Function.update (proj s w) j (if j.val < s then Complex.exp t else t) := by
  funext i
  by_cases h : i = j <;> simp [proj, h]

theorem proj_deriv (hf : DifferentiableAt ℂ f (proj s w)) (j : Fin n) :
    HasDerivAt (fun t => f (proj s (Function.update w j t))) (mixed s f (proj s w) j) (w j) := by
  have h := (SharpLN.Annular.coordinate_diff hf j).hasDerivAt
  simp only [proj_update, mixed]
  by_cases hi : j.val < s
  · have he : proj s w j = Complex.exp (w j) := by simp [proj, hi]
    rw [he] at h
    simpa only [hi, ↓reduceIte, he, Function.comp_def, mul_comm] using
      h.comp (w j) (Complex.hasDerivAt_exp (w j))
  · have he : proj s w j = w j := by simp [proj, hi]
    simpa only [hi, ↓reduceIte, he, one_mul] using h

theorem descend_mixed (h : Invariant s R f) (ha : AnalyticOnNhd ℂ f (domain n s R))
    (hw : w ∈ domain n s R) (j : Fin n) :
    mixed s (descend s f) (proj s w) j = deriv (fun t => f (Function.update w j t)) (w j) := by
  have hd := proj_deriv (descend_analytic h ha hw (proj_regular s w)).differentiableAt j
  symm
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  have hu : Continuous (Function.update w j) := by fun_prop
  have hmem : Function.update w j (w j) ∈ domain n s R := by simpa
  filter_upwards [hu.continuousAt.preimage_mem_nhds (domain_open.mem_nhds hmem)] with t ht
  exact (descend_proj h ht).symm

theorem mixed_singular (hz : z ∉ regular n s) (j : Fin n) :
    mixed s (descend s f) z j = 0 := by
  unfold regular at hz
  simp only [mem_ofPred_eq, not_forall, not_ne_iff] at hz
  obtain ⟨i,hi,he⟩ := hz
  by_cases h : i = j
  · subst i; simp only [mixed, hi, ↓reduceIte, he, zero_mul]
  · have hn (t : ℂ) : Function.update z j t ∉ regular n s :=
      fun hu => hu i hi (by rw [Function.update_of_ne h, he])
    simp only [mixed, descend, hn, ↓reduceIte, deriv_const, mul_zero]

end SharpPeriods.Boxes.Cover
