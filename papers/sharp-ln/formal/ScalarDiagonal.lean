module

public import ScalarRule

/-! # Exact diagonal count of the inverse map -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed

def node (n j : ℕ) := (a n * j - 1) / ((j : ℝ) + 1)
def diagonal (n : ℕ) := {x ∈ G | f n x = x}

variable {n j : ℕ} {x : ℝ}

theorem node_mem (hn : 2 ≤ n) (hj : j ∈ Ioo 0 (2*n)) : node n j ∈ G := by
  have ht : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj.1
  have hq : (j : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hj.2
  have hu : (j : ℝ) / n < 2 := (div_lt_iff₀ ht).mpr hq
  rw [div_eq_mul_inv] at hu
  have hden : 0 < (j : ℝ) + 1 := by linarith
  constructor
  · apply (lt_div_iff₀ hden).mpr
    nlinarith [a_gt hn]
  apply (div_lt_iff₀ hden).mpr
  unfold a
  linarith

theorem phase_eq (hn : 2 ≤ n) (hx : x ∈ G) : phase n x = j ↔ x = node n j := by
  have h₁ := (sub_pos.mpr (hx.2.trans (a_gt hn))).ne'
  have h₂ : (j : ℝ) + 1 ≠ 0 := by positivity
  rw [phase,node,div_eq_iff h₁,eq_div_iff h₂]
  constructor <;> intro h <;> linarith

theorem phase_mem (hn : 2 ≤ n) (hx : x ∈ G) : phase n x ∈ Ioo 0 (↑(2*n) : ℝ) := by
  have h₁ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₂ := sub_pos.mpr (hx.2.trans (a_gt hn))
  refine ⟨div_pos (by linarith [hx.1]) h₂,(div_lt_iff₀ h₂).mpr ?_⟩
  unfold a
  push_cast
  nlinarith [mul_inv_cancel₀ h₁.ne',hx.2]

theorem diagonal_eq (hn : 2 ≤ n) : diagonal n = node n '' Ioo 0 (2*n) := by
  have ht : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < a n + 1 := by linarith [a_gt hn]
  have hd : 2 * Real.pi * (n : ℝ)^2 * (a n + 1) ≠ 0 := by positivity
  ext x
  constructor
  · rintro ⟨hx,he⟩
    have hh := (image_inverse hn hx).2
    rw [he,h,add_eq_left,div_eq_zero_iff] at hh
    obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp (hh.resolve_right hd)
    have ek : (k : ℝ) = phase n x := by
      rw [mul_comm Real.pi] at hk
      exact mul_right_cancel₀ Real.pi_ne_zero hk
    have hm := phase_mem hn hx
    rw [← ek] at hm
    have hp : 0 < k := by exact_mod_cast hm.1
    obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
    have hj : j ∈ Ioo 0 (2*n) := ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩
    refine ⟨j,hj,((phase_eq hn hx).mp ?_).symm⟩
    exact_mod_cast ek.symm
  rintro ⟨j,hj,rfl⟩
  have hx := node_mem hn hj
  have hh : h n (node n j) = node n j := by
    rw [h,(phase_eq hn hx).mpr rfl,mul_comm Real.pi,Real.sin_nat_mul_pi,zero_div,add_zero]
  exact ⟨hx,by simpa only [hh] using inverse hn hx⟩

theorem diagonal_count (hn : 2 ≤ n) : (diagonal n).Finite ∧ (diagonal n).ncard = 2*n - 1 := by
  have hi : InjOn (node n) (Ioo 0 (2*n)) := by
    intro i hi j hj e
    have hk := (phase_eq hn (node_mem hn hi)).mpr rfl
    rw [e,(phase_eq hn (node_mem hn hj)).mpr rfl] at hk
    exact_mod_cast hk.symm
  rw [diagonal_eq hn]
  exact ⟨(finite_Ioo _ _).image _,by simp [hi.ncard_image]⟩

end Pfaffian.Fixed
