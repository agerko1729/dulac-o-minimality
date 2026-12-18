module

public import SharpLN.ProductDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# An open product for regular target shifts

Dilation with a logarithmic buffer places the original
counting locus in the interior. The regraded format
depends only on the initial format.
-/

namespace SharpLN.Annular.Multiplicity

open Set Function SharpLN.Annular.Dilation

noncomputable section

set_option autoImplicit false

variable {n B m : ℕ} {l : ℝ} {A : Product (Fin n)}

def buffer (B : ℕ) : ℝ := 1/((B : ℝ)+1)

theorem buffer_pos (B : ℕ) : 0 < buffer B := by unfold buffer; positivity

theorem buffer_exp (h : 2 ≤ B) : Real.exp (buffer B) ≤ 1+1/(B : ℝ) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have he := Real.add_one_le_exp (-buffer B)
  rw [Real.exp_neg,← one_div] at he
  have ht := (le_div_iff₀ (Real.exp_pos _)).mp he
  rw [show -buffer B+1 = (B : ℝ)/(B+1) by unfold buffer; field_simp; ring,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < (B : ℝ)+1)] at ht
  rw [show (1 : ℝ)+1/(B : ℝ) = (B+1)/B by field_simp,le_div_iff₀ hb]
  linarith

theorem buffer_le (G : Chain A l m B) : Real.exp (buffer B) ≤ l := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by have := G.format_ge; omega)
  have ht := (div_le_iff₀ (sub_pos.mpr G.enlarged)).mp G.gap_le
  have h : 1/(B : ℝ) ≤ l-1 := (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact ht)
  linarith [buffer_exp G.format_ge]

def budget (B : ℕ) := FrameChart.format (elementary (B+1)) B

theorem budget_primrec : Primrec budget :=
  FrameChart.format_primrec.comp (elementary_primrec.comp Primrec.succ) Primrec.id

def chartAt (G : Chain A l m B) :
    FrameChart (source A (buffer_pos B)) (ratio (buffer B)) (A.P l) A.frame n (elementary (B+1)) := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by have := G.format_ge; omega)
  have he : Real.exp (buffer B) ≤ 2 := by
    have ht := one_div_le_one_div_of_le zero_lt_one hb
    linarith [buffer_exp G.format_ge]
  have hi : 1 / buffer B ≤ (↑(B+1) : ℝ) := by simp [buffer]
  have hd : n ≤ B+1 := by have ht := G.dim_le; simp only [Fintype.card_fin] at ht; omega
  let T := Dilation.chart A (buffer_pos B) he hi hd
  refine { T with into := ?_ }
  intro z hz
  have ht := T.into hz
  exact ⟨fun j => (ht.1 j).trans_le (buffer_le G),fun j hj => (ht.2 j hj).trans_le
    (mul_le_mul_of_nonneg_right (buffer_le G) (norm_nonneg _))⟩

def smaller (h : ℝ) (x : Fin n → ℂ) : Fin n → ℂ := (ratio h : ℂ)⁻¹ • x

theorem scale_smaller (h : ℝ) (x : Fin n → ℂ) : scale h (smaller h x) = x := by
  have hn : (ratio h : ℂ) ≠ 0 := by unfold ratio; exact_mod_cast (Real.exp_ne_zero _)
  exact smul_inv_smul₀ hn x

theorem smaller_maps (h : ℝ) (hp : 0 < h) {x : Fin n → ℂ} (hx : x ∈ A.P (ratio h)) :
    smaller h x ∈ (source A hp).K 1 := by
  let z := smaller h x
  have hz : scale h z = x := scale_smaller h x
  have hc : 0 < ratio h := Real.exp_pos _
  apply (source A hp).P_subset_K
  refine ⟨fun i => ?_,fun i hi => ?_⟩
  · have h' := hx.1 i
    rw [← hz,norm_scale] at h'
    exact (mul_lt_mul_iff_right₀ hc).mp (by simpa using h')
  · have h' := hx.2 i hi
    rw [← hz,norm_scale,← mul_assoc,square] at h'
    change A.inner i / Real.exp h < 1 * ‖z i‖
    rw [one_mul,div_lt_iff₀ (Real.exp_pos h),mul_comm]
    exact h'

end
end SharpLN.Annular.Multiplicity
