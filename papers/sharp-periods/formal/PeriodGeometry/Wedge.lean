module

public import PeriodGeometry.LogPoint
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Open sectors with linear boundaries

After rotation, the rays have slopes plus and minus one.
The polar radius and angle recover the complex point, with
a single holomorphic determination of its logarithm.
-/

noncomputable section

set_option autoImplicit false

open Set Complex

namespace SharpPeriods.Wedge

def width : ℝ := Real.pi/4

theorem width_pos : 0 < width := by unfold width; positivity

theorem width_lt : width < 1 := by unfold width; linarith [Real.pi_lt_four]

def rotate (c : ℝ) (z : ℂ) := Complex.exp (-I*c)*z

def sector (c : ℝ) : Set ℂ := {z | |(rotate c z).im| < (rotate c z).re}

def polar (r θ : ℝ) : ℂ := r * Complex.exp (I*θ)

def branch (c : ℝ) (z : ℂ) := Complex.log (rotate c z) + I*c

theorem norm_rotate (c : ℝ) (z : ℂ) : ‖rotate c z‖ = ‖z‖ := by
  simp [rotate,Complex.norm_exp]

theorem rotate_polar (c r θ : ℝ) : rotate c (polar r θ) = polar r (θ-c) := by
  unfold rotate polar
  rw [mul_left_comm,← Complex.exp_add,ofReal_sub,mul_sub,neg_mul,sub_eq_neg_add]

theorem polar_arg (z : ℂ) : polar ‖z‖ z.arg = z := by
  rw [polar,mul_comm I]
  exact norm_mul_exp_arg_mul_I z

theorem polar_log {r θ : ℝ} (hr : 0 < r) (h : |θ| < width) :
    Complex.log (polar r θ) = (Real.log r : ℂ)+I*θ := by
  have he : polar r θ = Complex.exp ((Real.log r : ℂ)+I*θ) := by
    simp [polar,exp_add,← ofReal_exp,Real.exp_log hr]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  unfold width at h₁ h₂
  rw [he,Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]

theorem arg_iff {z : ℂ} (hz : z ≠ 0) : |z.arg| < width ↔ |z.im| < z.re := by
  have hw : width < Real.pi/2 := by unfold width; linarith [Real.pi_pos]
  by_cases h : 0 < z.re
  · let U := Ioo (-(Real.pi/2)) (Real.pi/2)
    have hu : z.arg ∈ U := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
    have ha : width ∈ U := ⟨by linarith [width_pos],hw⟩
    have hb : -width ∈ U := ⟨by linarith,by linarith [width_pos]⟩
    rw [abs_lt,← Real.strictMonoOn_tan.lt_iff_lt hb hu,← Real.strictMonoOn_tan.lt_iff_lt hu ha,
      tan_arg,Real.tan_neg,width,Real.tan_pi_div_four,lt_div_iff₀ h,div_lt_iff₀ h,abs_lt]
    simp
  · have h₁ : ¬ |z.arg| < width := fun ha => h ((abs_arg_lt_pi_div_two_iff.mp (ha.trans hw)).resolve_right hz)
    exact iff_of_false h₁ (fun ha => h ((abs_nonneg _).trans_lt ha))

theorem ne_zero {c : ℝ} {z : ℂ} (h : z ∈ sector c) : z ≠ 0 := by
  intro e
  simp [sector,rotate,e] at h

theorem polar_mem {c r θ : ℝ} (hr : 0 < r) (ha : |θ-c| < width) : polar r θ ∈ sector c := by
  have he : (polar r (θ-c)).arg = θ-c := by
    simpa [log_im] using congrArg Complex.im (polar_log hr ha)
  have hz : polar r (θ-c) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [sector,mem_ofPred_eq,rotate_polar,← arg_iff hz,he]
  exact ha

theorem branch_polar {c r θ : ℝ} (hr : 0 < r) (ha : |θ-c| < width) :
    branch c (polar r θ) = (Real.log r : ℂ)+I*θ := by
  rw [branch,rotate_polar,polar_log hr ha,ofReal_sub,mul_sub]
  abel

theorem branch_analytic {c : ℝ} {z : ℂ} (h : z ∈ sector c) : AnalyticAt ℂ (branch c) z := by
  have hp : 0 < (rotate c z).re := (abs_nonneg _).trans_lt h
  have ha : AnalyticAt ℂ (rotate c) z := analyticAt_const.mul analyticAt_id
  exact (ha.clog (Or.inl hp)).add analyticAt_const

theorem inverse {c : ℝ} {z : ℂ} (hz : z ∈ sector c) :
    ∃ u : ℝ, |u| < 1 ∧ polar ‖z‖ (c+width*u) = z := by
  have hn : rotate c z ≠ 0 := mul_ne_zero (exp_ne_zero _) (ne_zero hz)
  let a := (rotate c z).arg
  have ha : |a| < width := (arg_iff hn).mpr hz
  refine ⟨a/width,?_,?_⟩
  · rwa [abs_div,abs_of_pos width_pos,div_lt_one width_pos]
  · apply mul_left_cancel₀ (exp_ne_zero (-I*c))
    change rotate c (polar ‖z‖ (c+width*(a/width))) = rotate c z
    rw [rotate_polar,mul_div_cancel₀ _ width_pos.ne',add_sub_cancel_left,← norm_rotate c z]
    exact polar_arg _

def center (i : Fin 8) := ((i.val : ℝ)-3)*width

theorem cover {z : ℂ} (hz : z ≠ 0) : ∃ i : Fin 8, z ∈ sector (center i) := by
  let t := z.arg/width + 4
  have ht : 0 < t := by
    have he : -4 < z.arg/width := (lt_div_iff₀ width_pos).mpr (by unfold width; linarith [neg_pi_lt_arg z])
    unfold t; linarith
  have ht' : t ≤ 8 := by
    have he : z.arg/width ≤ 4 := (div_le_iff₀ width_pos).mpr (by unfold width; linarith [arg_le_pi z])
    unfold t; linarith
  let j := ⌈t⌉₊
  have h1 : 0 < j := Nat.ceil_pos.mpr ht
  have h8 : j ≤ 8 := Nat.ceil_le.mpr ht'
  let i : Fin 8 := ⟨j-1,by omega⟩
  refine ⟨i,?_⟩
  have hlo : (i.val : ℝ) < t := Nat.lt_ceil.mp (by change j-1 < j; omega)
  have hhi : t ≤ (i.val : ℝ)+1 := by
    have he : i.val+1 = j := by change (j-1)+1 = j; omega
    exact_mod_cast (Nat.ceil_le.mp (show j ≤ i.val+1 by omega) : t ≤ (↑(i.val+1) : ℝ))
  have hlow := (lt_div_iff₀ width_pos).mp (show (i.val : ℝ)-4 < z.arg/width by unfold t at hlo; linarith)
  have hhigh := (div_le_iff₀ width_pos).mp (show z.arg/width ≤ (i.val : ℝ)-3 by unfold t at hhi; linarith)
  have hdist : |z.arg-center i| < width := by
    unfold center
    rw [abs_lt]
    constructor <;> linarith [width_pos]
  rw [← polar_arg z]
  exact polar_mem (norm_pos_iff.mpr hz) hdist

end SharpPeriods.Wedge