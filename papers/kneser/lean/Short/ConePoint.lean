import Short.KneserGeometry

/-! Coarse rational enclosures for the first upper fixed point of exp. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Real

private theorem exp_lo : 1.37 < exp 0.315 ∧ exp 0.315 < 1.371 := by
  have h := exp_bound (x:=0.315) (by norm_num) (n:=6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_le] at h
  constructor <;> linarith

private theorem exp_hi : 1.379 < exp 0.322 ∧ exp 0.322 < 1.38 := by
  have h := exp_bound (x:=0.322) (by norm_num) (n:=6) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_le] at h
  constructor <;> linarith

private def defect (x : ℝ) : ℝ := x - exp x * cos (sqrt ((exp x)^2 - x^2))

private theorem defect_lo : defect 0.315 < 0 := by
  let y := sqrt ((exp 0.315)^2 - 0.315^2)
  have hy : 0 ≤ y := sqrt_nonneg _
  have hy' : y^2 = (exp 0.315)^2 - 0.315^2 :=
    sq_sqrt (by nlinarith only [exp_lo.1])
  have ht : 1.33 < y ∧ y < 1.335 := by
    constructor <;> nlinarith only [exp_lo.1,exp_lo.2,hy,hy']
  have hs : 0.235 < π/2-y := by linarith only [ht.2,pi_gt_d4]
  have hu : π/2-y ≤ 1/4 := by linarith only [ht.1,pi_lt_d4]
  have hv := sin_ge_sub_cube (show 0 ≤ π/2-y by linarith)
  rw [sin_pi_div_two_sub] at hv
  have hq := pow_le_pow_left₀ (show 0 ≤ π/2-y by linarith) hu 3
  have hc : 0.232 < cos y := by linarith
  change 0.315 - exp 0.315 * cos y < 0
  nlinarith only [exp_lo.1,hc]

private theorem defect_hi : 0 < defect 0.322 := by
  let y := sqrt ((exp 0.322)^2 - 0.322^2)
  have hy : 0 ≤ y := sqrt_nonneg _
  have hy' : y^2 = (exp 0.322)^2 - 0.322^2 :=
    sq_sqrt (by nlinarith only [exp_hi.1])
  have ht : 1.34 < y ∧ y < π/2 := by
    constructor <;> nlinarith only [exp_hi.1,exp_hi.2,hy,hy',pi_gt_three]
  have hv := sin_le (sub_nonneg.mpr ht.2.le)
  rw [sin_pi_div_two_sub] at hv
  have hc : cos y < 0.231 := by linarith only [hv,ht.1,pi_lt_d4]
  change 0 < 0.322 - exp 0.322 * cos y
  nlinarith only [exp_hi.1,exp_hi.2,hc]

variable {L : ℂ}

theorem re_bounds (pt : IsUpperFixed L) : 0.315 ≤ L.re ∧ L.re ≤ 0.322 := by
  have hc : Continuous defect := by unfold defect; fun_prop
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc (show (0.315:ℝ) ≤ 0.322 by norm_num)
    hc.continuousOn ⟨defect_lo.le,defect_hi.le⟩
  have hA : FirstFixedPoint a :=
    ⟨by linarith [ha.1],by linarith [ha.2],(sub_eq_zero.mp heq).symm⟩
  rw [pt.re.unique hA]
  exact ha

theorem radius_bounds (pt : IsUpperFixed L) : 1.37 < ‖L‖ ∧ ‖L‖ < 1.38 := by
  rw [pt.radius]
  exact ⟨exp_lo.1.trans_le (exp_le_exp.mpr (re_bounds pt).1),
    (exp_le_exp.mpr (re_bounds pt).2).trans_lt exp_hi.2⟩

theorem im_bounds (pt : IsUpperFixed L) : 1.33 < L.im ∧ L.im < π/2 := by
  have h : ‖L‖^2 = L.re^2 + L.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  constructor
  · nlinarith only [h,(radius_bounds pt).1,(re_bounds pt).1,(re_bounds pt).2,pt.pos]
  · linarith [Complex.abs_im_le_norm L,le_abs_self L.im,(radius_bounds pt).2,pi_gt_three]

theorem two_fifths_pi_lt (pt : IsUpperFixed L) : 2*π/5 < L.im := by
  linarith only [pi_lt_d2,(im_bounds pt).1]

end Short.Kneser.Seam
