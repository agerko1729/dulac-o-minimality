module

public import ScalarDiagonal
public import ScalarDisc
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Fixed local data cannot bound the number of diagonal intersections -/

@[expose] public section
noncomputable section
open Set
namespace Pfaffian.Fixed

def U : Set ℝ := Ioo (-1/16) (1/16)

def functionGraph (D : Set ℝ) (q : ℝ → ℝ) : Set (Fin 2 → ℝ) :=
  {z | z 0 ∈ D ∧ q (z 0) = z 1}

/-- Four bounded holomorphic entries on the doubled disc. These
ordinary derivative polynomials have bounded coefficients and degrees.
Multiplication by 1/8 gives the normalized derivative on this disc. -/
def DiscRule (q : ℝ → ℝ) : Prop :=
  ∃ t c : ℝ, 0 < t ∧ t ≤ 8 ∧ 0 < c ∧ c ≤ 1/8 ∧
  ∃ v S C Q : ℂ → ℂ,
    (∀ x ∈ Ioo (-1/8 : ℝ) (1/8),
      (v x).im = 0 ∧ (S x).im = 0 ∧ (C x).im = 0 ∧ Q x = (q x : ℂ)) ∧
    ∀ z : ℂ, ‖z‖ < 1/8 →
      ‖v z‖ ≤ 8/7 ∧ ‖S z‖ < 2 ∧ ‖C z‖ < 2 ∧ ‖Q z‖ ≤ 49/33 ∧
      HasDerivAt v (v z ^ 2) z ∧ HasDerivAt S (t * v z ^ 2 * C z) z ∧
      HasDerivAt C (-t * v z ^ 2 * S z) z ∧
      HasDerivAt Q (-c * Q z ^ 2 * (2 * v z ^ 3 * C z - t * v z ^ 4 * S z)) z

theorem disc_rule {n : ℕ} (hn : 2 ≤ n) : DiscRule (rule n) := by
  obtain ⟨ht,ht',hc,hc'⟩ := coefficients hn
  refine ⟨t n,c n,ht,ht',hc,hc',v n,S n,C n,Q n,?_,?_⟩
  · intro x hx
    have hd : a n - x ≠ 0 := by linarith [hx.2,a_gt hn]
    have he : t n * (a n - x)⁻¹ - Real.pi = Real.pi * phase n x := by
      unfold t phase
      field_simp
      ring
    have hv : v n x = (↑(a n - x)⁻¹ : ℂ) := by simp [v]
    have ha : arg n x = (↑(Real.pi * phase n x) : ℂ) := by
      rw [← he,arg,hv]
      push_cast
      rfl
    have hs : S n x = (↑(Real.sin (Real.pi * phase n x)) : ℂ) := by
      rw [S,ha,Complex.ofReal_sin]
    have hk : C n x = (↑(Real.cos (Real.pi * phase n x)) : ℂ) := by
      rw [C,ha,Complex.ofReal_cos]
    refine ⟨by rw [hv,Complex.ofReal_im],by rw [hs,Complex.ofReal_im],
      by rw [hk,Complex.ofReal_im],?_⟩
    have e : 1 + c n * (a n - x)⁻¹ ^ 2 * Real.cos (Real.pi * phase n x) = rate n x := by
      simp only [rate,c,div_eq_mul_inv,mul_inv_rev,inv_pow]
      ring
    rw [Q,R,hv,hk,rule,← e]
    push_cast
    rfl
  intro z hz
  obtain ⟨hv,hs,hk,hR,hq⟩ := disc_bounds hn hz
  have hd : (a n : ℂ) - z ≠ 0 := norm_pos_iff.mp (by linarith [denom_bound hn hz])
  have dv : HasDerivAt (v n) (v n z ^ 2) z := by
    convert ((hasDerivAt_id' z).const_sub (a n : ℂ)).inv hd using 1 <;>
      first | rfl | simp [v,inv_pow]
  have da : HasDerivAt (arg n) (t n * v n z ^ 2) z :=
    (dv.const_mul (t n : ℂ)).sub_const (Real.pi : ℂ)
  have ds : HasDerivAt (S n) (t n * v n z ^ 2 * C n z) z := by
    convert da.csin using 1 <;> first | rfl | (unfold C; ring)
  have dc : HasDerivAt (C n) (-t n * v n z ^ 2 * S n z) z := by
    convert da.ccos using 1 <;> first | rfl | (unfold S; ring)
  have dr : HasDerivAt (R n) (c n * (2 * v n z ^ 3 * C n z - t n * v n z ^ 4 * S n z)) z := by
    convert ((((dv.pow 2).const_mul (c n : ℂ)).mul dc).const_add 1) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply]; push_cast; ring)
  refine ⟨hv,hs,hk,hq,dv,ds,dc,?_⟩
  convert dr.inv hR using 1 <;> first | rfl | (simp only [Q,div_eq_mul_inv,inv_pow]; ring)

/-- The rule on the whole interval is uniquely determined by its restriction. -/
theorem continuation {q r : ℝ → ℝ} (hq : AnalyticOnNhd ℝ q G) (hr : AnalyticOnNhd ℝ r G)
    (he : EqOn q r U) : EqOn q r G := by
  apply hq.eqOn_of_preconnected_of_eventuallyEq hr isPreconnected_Ioo (show (0:ℝ) ∈ G by norm_num [G])
  filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ U by norm_num [U])] with x hx
  exact he hx

def Obstruction : Prop :=
  ∀ N : ℕ, ∃ f q : ℝ → ℝ, f '' G = G ∧ AnalyticOnNhd ℝ f G ∧ AnalyticOnNhd ℝ q G ∧
    DiscRule q ∧ (∀ x ∈ G, HasDerivAt f (q (f x)) x) ∧
    {x ∈ G | f x = x}.Finite ∧ N < {x ∈ G | f x = x}.ncard

theorem obstruction : Obstruction := by
  intro N
  let n := N + 2
  have hn : 2 ≤ n := by omega
  obtain ⟨he,ha,hd⟩ := scalar hn
  obtain ⟨hf,hc⟩ := diagonal_count hn
  refine ⟨f n,rule n,he,ha,analytic_rule hn,disc_rule hn,hd,hf,?_⟩
  change N < (diagonal n).ncard
  rw [hc]
  omega

end Pfaffian.Fixed
