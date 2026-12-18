module

public import SharpLN.FrameComposition
public import SharpLN.MorseBox
import Mathlib.Tactic.Linarith

/-!
# Moving the counting locus into an open real box

Reserve half the logarithmic buffer for a dilation.
A puncture keeps inner radius zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Dilation

noncomputable section

open MvPolynomial SharpLN.Polynomial

variable {n k : ℕ} (A : Product (Fin n)) {h : ℝ} (hp : 0 < h)

def ratio (h : ℝ) := Real.exp (h / 2)

include hp in
theorem greater : 1 < ratio h := Real.one_lt_exp_iff.mpr (half_pos hp)

theorem square (h : ℝ) : ratio h * ratio h = Real.exp h := by
  rw [ratio, ← Real.exp_add, add_halves]

def source : Product (Fin n) where
  euler := A.euler
  inner j := A.inner j / Real.exp h
  nonneg j hj := div_nonneg (A.nonneg j hj) (Real.exp_pos h).le
  le_one j hj := (div_le_one (Real.exp_pos h)).mpr
    ((A.le_one j hj).trans (Real.one_lt_exp_iff.mpr hp).le)

def scale (h : ℝ) (z : Fin n → ℂ) (i : Fin n) := (ratio h : ℂ) * z i

theorem norm_scale (z : Fin n → ℂ) (i : Fin n) : ‖scale h z i‖ = ratio h * ‖z i‖ := by
  rw [scale, norm_mul, Complex.norm_of_nonneg (show 0 ≤ ratio h from (Real.exp_pos _).le)]

theorem into {z : Fin n → ℂ} (hz : z ∈ (source A hp).P (ratio h)) :
    scale h z ∈ A.P (Real.exp h) := by
  have hc : 0 < ratio h := Real.exp_pos _
  constructor
  · intro i
    rw [norm_scale, ← square]
    exact mul_lt_mul_of_pos_left (hz.1 i) hc
  · intro i hi
    have hx := hz.2 i hi
    change A.inner i / Real.exp h < ratio h * ‖z i‖ at hx
    rw [div_lt_iff₀ (Real.exp_pos h), mul_comm] at hx
    rwa [norm_scale]

def left (i : Fin n) : ℝ := if i ∈ A.euler then A.inner i / Real.exp h else -1

def box (h : ℝ) := Morse.box (left (h := h) A) 1

theorem in_box {x : Fin n → ℝ} (hx : x ∈ box A h) :
    complexify x ∈ (source A hp).K 1 ∧ ∀ i ∈ A.euler, 0 < x i := by
  have hi (i) (hi : i ∈ A.euler) : A.inner i / Real.exp h < x i := by
    simpa [left, hi] using (hx i).1
  have hpos (i) (ht : i ∈ A.euler) : 0 < x i := ((source A hp).nonneg i ht).trans_lt (hi i ht)
  refine ⟨⟨fun i => ?_, fun i ht => ?_⟩, hpos⟩
  · change ‖(x i : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    refine ⟨?_, (hx i).2.le⟩
    by_cases ht : i ∈ A.euler
    · linarith [hpos i ht]
    · simpa [left, ht] using (hx i).1.le
  · change (x i : ℂ) ≠ 0 ∧ A.inner i / Real.exp h ≤ 1 * ‖(x i : ℂ)‖
    rw [one_mul, Complex.norm_of_nonneg (hpos i ht).le]
    exact ⟨by exact_mod_cast (hpos i ht).ne', (hi i ht).le⟩

include hp in
theorem lift {z : Fin n → ℂ} (hz : z ∈ A.K 1)
    (hr : ∀ i, (z i).im = 0) (ht : ∀ i ∈ A.euler, 0 < (z i).re) :
    ∃ x ∈ box A h, scale h (complexify x) = z := by
  let x := fun i => (z i).re / ratio h
  have hc : 0 < ratio h := Real.exp_pos _
  have he (i) : ((z i).re : ℂ) = z i := Complex.ext rfl (hr i).symm
  refine ⟨x, fun i => ?_, funext fun i => ?_⟩
  · have hb : |(z i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (hz.1 i)
    unfold left
    refine ⟨?_, (div_lt_one hc).mpr ((abs_le.mp hb).2.trans_lt (greater hp))⟩
    by_cases hi : i ∈ A.euler
    · rw [ite_eq_left hi]
      have hw := ht i hi
      have hm : A.inner i ≤ (z i).re := by
        have := (hz.2 i hi).2
        rw [one_mul, ← he i, Complex.norm_of_nonneg hw.le] at this
        exact this
      exact (div_le_div_of_nonneg_right hm (Real.exp_pos _).le).trans_lt
        (div_lt_div_of_pos_left hw hc (Real.exp_lt_exp.mpr (half_lt_self hp)))
    · rw [ite_eq_right hi]
      exact (lt_div_iff₀ hc).mpr (by linarith [greater hp, (abs_le.mp hb).1])
  · change (ratio h : ℂ) * (x i : ℂ) = _
    rw [← Complex.ofReal_mul, show ratio h * x i = (z i).re from mul_div_cancel₀ _ hc.ne', he]

theorem delta (z : Fin n → ℂ) (i j : Fin n) :
    (source A hp).D i (fun x => scale h x j) z =
      if i = j then (if i ∈ A.euler then scale h z i else (ratio h : ℂ)) else 0 := by
  by_cases he : i = j
  · subst j
    by_cases ht : i ∈ A.euler <;> simp [Product.D, scale, source, ht, mul_comm]
  · simp [Product.D, scale, he, Ne.symm he]

def elementary (k : ℕ) := 2*k+2

theorem elementary_primrec : Primrec elementary :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _)

variable (he : Real.exp h ≤ 2) (hi : 1 / h ≤ (k : ℝ)) (hd : n ≤ k)

include hp he in
theorem factor_bound : ‖(ratio h : ℂ)‖ ≤ (elementary k : ℝ) := by
  rw [Complex.norm_of_nonneg (show 0 ≤ ratio h from (Real.exp_pos _).le)]
  exact ((Real.exp_le_exp.mpr (half_le_self hp.le)).trans he).trans
    (by exact_mod_cast (show 2 ≤ elementary k by unfold elementary; omega))

def chain : Chain (source A hp) (ratio h) n (elementary k) where
  format_ge := by unfold elementary; omega
  dim_le := by simp only [Fintype.card_fin]; unfold elementary; omega
  length_le := by unfold elementary; omega
  enlarged := greater hp
  gap_le := by
    refine (one_div_le_one_div_of_le (half_pos hp)
      (show h / 2 ≤ ratio h - 1 by unfold ratio; linarith [Real.add_one_le_exp (h / 2)])).trans ?_
    rw [show 1 / (h / 2) = 2 * (1 / h) by ring]
    unfold elementary
    push_cast
    linarith
  val := scale h
  rule i j := if i = j then (if i ∈ A.euler then X (.inr i) else C (ratio h : ℂ)) else 0
  holomorphic _ _ := differentiableAt_pi.mpr fun _ => (differentiableAt_apply _ _).const_mul _
  bounded _ hz i := (((into A hp hz).1 i).le.trans he).trans
    (by exact_mod_cast (show 2 ≤ elementary k by unfold elementary; omega))
  degree_le i j := by split_ifs <;> simp [elementary]
  norm_le i j := by
    split_ifs
    · simp only [norm₁_X]; exact_mod_cast (show 1 ≤ elementary k by unfold elementary; omega)
    · rw [norm₁_C]; exact factor_bound hp he
    · simp
  ode z _ i j := by
    rw [delta]
    split_ifs <;> simp [onGraph]

def chart : FrameChart (source A hp) (ratio h) (A.P (Real.exp h)) A.frame n (elementary k) where
  chain := chain A hp he hi hd
  map := scale h
  coord := id
  entry _ _ := rfl
  into _ hz := into A hp hz
  multiplier i j := if i = j then if i ∈ A.euler then 1 else C (ratio h : ℂ) else 0
  degree_le i j := by split_ifs <;> simp
  norm_le i j := by
    split_ifs
    · simp [elementary]; linarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [norm₁_C]; exact factor_bound hp he
    · simp
  frame_eq z _ i j := by
    rw [delta]
    by_cases heq : i = j
    · subst j
      by_cases ht : i ∈ A.euler <;> simp [Product.frame, onGraph, ht]
    · simp [heq, onGraph]

end

end SharpLN.Annular.Dilation
