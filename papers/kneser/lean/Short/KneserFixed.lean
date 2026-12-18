import Short.KneserTile
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The endpoint equation selects a unique real geometry. -/

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology

private theorem first_order {a b : ℝ} (ha : FirstFixedPoint a) (hb : FirstFixedPoint b)
    (hab : a < b) : False := by
  have exa := Real.exp_pos a
  have exb := Real.exp_pos b
  have hba : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h₁ : a * Real.exp b < b * Real.exp a := by
    have h₂ : a < b * (a - b + 1) := by
      nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hb.lt_one)]
    have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) hb.pos.le
    rw [Real.exp_sub, ← mul_div_assoc] at h₃
    exact (lt_div_iff₀ exb).mp (h₂.trans_le h₃)
  have h₂ : Real.exp a - a ≤ Real.exp b - b := by
    have h := Real.add_one_le_exp (b - a)
    rw [Real.exp_sub, le_div_iff₀ exa] at h
    have h' := mul_nonneg (sub_nonneg.mpr hab.le)
      (sub_nonneg.mpr (show 1 ≤ Real.exp a by linarith [ha.pos, Real.add_one_le_exp a]))
    nlinarith
  have ea := Real.add_one_le_exp a
  have eb := Real.add_one_le_exp b
  have h₃ : (Real.exp a)^2 - a^2 < (Real.exp b)^2 - b^2 := by
    have hh := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ Real.exp a + a by linarith [ha.pos])
    have hh' := mul_lt_mul_of_pos_left (show Real.exp a + a < Real.exp b + b by linarith)
      (show 0 < Real.exp b - b by linarith)
    nlinarith
  have hs := Real.sqrt_lt_sqrt (show 0 ≤ (Real.exp a)^2 - a^2 by nlinarith [ha.pos]) h₃
  have hb' : Real.sqrt ((Real.exp b)^2 - b^2) ≤ Real.exp b := by
    rw [Real.sqrt_le_iff]
    exact ⟨exb.le, by linarith [sq_nonneg b]⟩
  have hh := Real.strictAntiOn_cos
    ⟨Real.sqrt_nonneg _, (hs.le.trans hb').trans hb.exp_lt_pi.le⟩
    ⟨Real.sqrt_nonneg _, hb'.trans hb.exp_lt_pi.le⟩ hs
  have hc := mul_lt_mul_of_pos_left hh (mul_pos exa exb)
  have hc' : Real.exp a * b < Real.exp b * a := by
    calc
      _ = Real.exp a * Real.exp b * Real.cos (Real.sqrt ((Real.exp b)^2 - b^2)) := by
        rw [mul_assoc, hb.endpoint]
      _ < Real.exp a * Real.exp b * Real.cos (Real.sqrt ((Real.exp a)^2 - a^2)) := hc
      _ = _ := by rw [mul_comm (Real.exp a) (Real.exp b), mul_assoc, ha.endpoint]
  linarith

theorem FirstFixedPoint.unique {a b : ℝ} (ha : FirstFixedPoint a) (hb : FirstFixedPoint b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (first_order ha hb h).elim
  · exact h
  · exact (first_order hb ha h).elim

theorem exists_unique_firstFixedPoint : ∃! a, FirstFixedPoint a := by
  let f (x : ℝ) := x - Real.exp x * Real.cos (Real.sqrt ((Real.exp x)^2 - x^2))
  have hc : Continuous f := by unfold f; fun_prop
  have hp := Real.pi_gt_three
  have h0 : f 0 < 0 := by
    have hh : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simpa [f] using hh
  have h1 : 0 < f 1 := by
    have he := Real.exp_one_gt_d9
    have he' := Real.exp_one_lt_three
    have h₁ : 2 < Real.sqrt ((Real.exp 1)^2 - 1) := by
      have hh := Real.sq_sqrt (show 0 ≤ (Real.exp 1)^2 - 1 by nlinarith)
      nlinarith [Real.sqrt_nonneg ((Real.exp 1)^2 - 1)]
    have h₂ : Real.sqrt ((Real.exp 1)^2 - 1) ≤ 3 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    have hh := Real.strictAntiOn_cos
      (show Real.pi / 2 ∈ Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
      (show Real.sqrt ((Real.exp 1)^2 - 1) ∈ Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
      (by linarith [Real.pi_lt_four])
    rw [Real.cos_pi_div_two] at hh
    simp only [f, one_pow]
    nlinarith
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn ⟨h0.le, h1.le⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (by rintro rfl; linarith)
  have ha1 : a < 1 := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hA : FirstFixedPoint a := ⟨ha0,ha1,(sub_eq_zero.mp heq).symm⟩
  exact ⟨a,hA,fun _ hb => hb.unique hA⟩

end Short.Kneser
