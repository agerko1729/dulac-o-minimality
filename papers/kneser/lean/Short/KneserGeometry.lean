import Short.KneserUnivalent
import Short.KneserFixed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Relation between the explicit half-open tile and the initial region
of Trappmann and Kouznetsov (arXiv:1006.3981, (10) and Theorem 5). -/

noncomputable section
namespace Short.Kneser
open Set

/-- The upper fixed point of the principal logarithm. -/
structure IsUpperFixed (L : ℂ) : Prop where
  fixed : Complex.exp L = L
  pos : 0 < L.im
  lt_pi : L.im < Real.pi

variable {L : ℂ} {a : ℝ}

theorem IsUpperFixed.radius (h : IsUpperFixed L) : ‖L‖ = Real.exp L.re := by
  simpa only [Complex.norm_exp] using congrArg norm h.fixed.symm

theorem IsUpperFixed.height (h : IsUpperFixed L) :
    Real.sqrt ((Real.exp L.re)^2 - L.re^2) = L.im := by
  rw [← h.radius, Complex.sq_norm,Complex.normSq_apply,
    show L.re * L.re + L.im * L.im - L.re^2 = L.im^2 by ring,
    Real.sqrt_sq h.pos.le]

theorem IsUpperFixed.re (h : IsUpperFixed L) : FirstFixedPoint L.re := by
  have hr : Real.exp L.re * Real.cos L.im = L.re := by
    simpa only [Complex.exp_re] using congrArg Complex.re h.fixed
  have hi : Real.exp L.re * Real.sin L.im = L.im := by
    simpa only [Complex.exp_im] using congrArg Complex.im h.fixed
  have he := Real.exp_pos L.re
  have hpos : 0 < L.re := by
    have hh := mul_lt_mul_of_pos_left (Real.sin_lt h.pos) he
    rw [hi] at hh
    have hh' : 1 < Real.exp L.re := by nlinarith [h.pos]
    exact Real.exp_lt_exp.mp (by rwa [Real.exp_zero])
  have hc : 0 < Real.cos L.im := by nlinarith
  have hd : L.im < Real.pi / 2 := by
    by_contra h'
    have hh := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi / 2 ∈ Icc 0 Real.pi by constructor <;> linarith [Real.pi_pos])
      ⟨h.pos.le,h.lt_pi.le⟩ (le_of_not_gt h')
    rw [Real.cos_pi_div_two] at hh
    linarith
  have hlt := Real.lt_tan h.pos hd
  rw [Real.tan_eq_sin_div_cos,lt_div_iff₀ hc] at hlt
  have hh := mul_lt_mul_of_pos_left hlt he
  rw [mul_left_comm,hr,hi] at hh
  exact ⟨hpos,by nlinarith [h.pos],by rwa [h.height]⟩

def upperPoint (a : ℝ) : ℂ := ⟨a,Real.sqrt ((Real.exp a)^2-a^2)⟩

theorem FirstFixedPoint.upper (ha : FirstFixedPoint a) : IsUpperFixed (upperPoint a) := by
  let b := Real.sqrt ((Real.exp a)^2 - a^2)
  have he := Real.exp_pos a
  have hab : a < Real.exp a := by linarith [Real.add_one_le_exp a]
  have hsq : 0 < (Real.exp a)^2 - a^2 := by nlinarith [ha.pos]
  have hb : 0 < b := Real.sqrt_pos.mpr hsq
  have hb2 : b^2 = (Real.exp a)^2 - a^2 := Real.sq_sqrt hsq.le
  have hb' : b < Real.pi := by nlinarith [ha.exp_lt_pi,ha.pos]
  refine ⟨?_,hb,hb'⟩
  apply Complex.ext
  · rw [Complex.exp_re]
    exact ha.endpoint
  · rw [Complex.exp_im]
    change Real.exp a * Real.sin b = b
    have hp := mul_pos he (Real.sin_pos_of_pos_of_lt_pi hb hb')
    have hs : (Real.exp a * Real.sin b)^2 + (Real.exp a * Real.cos b)^2 =
        (Real.exp a)^2 := by
      rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
    have hx : Real.exp a * Real.cos b = a := ha.endpoint
    rw [hx] at hs
    nlinarith

theorem IsUpperFixed.unique {M : ℂ} (h : IsUpperFixed L) (h' : IsUpperFixed M) : L = M := by
  have he := h.re.unique h'.re
  exact Complex.ext he (by rw [← h.height, ← h'.height, he])

theorem exists_unique_upperPoint : ∃! L, IsUpperFixed L := by
  obtain ⟨a,ha,_⟩ := exists_unique_firstFixedPoint
  exact ⟨upperPoint a,ha.upper,fun _ h => h.unique ha.upper⟩

theorem IsUpperFixed.nearest (h : IsUpperFixed L) {M : ℂ}
    (he : Complex.exp M = M) (hm : 0 < M.im) (hne : M ≠ L) : L.im < M.im := by
  by_contra hc
  exact hne ((show IsUpperFixed M from ⟨he,hm,(le_of_not_gt hc).trans_lt h.lt_pi⟩).unique h)

/-- The closed initial region with its two nonreal vertices deleted. -/
def initialRegion (L : ℂ) : Set ℂ :=
  {z | L.re ≤ z.re ∧ ‖z‖ ≤ ‖L‖ ∧ z ≠ L ∧ z ≠ star L}

theorem IsUpperFixed.subset_initialRegion (h : IsUpperFixed L) :
    insert (Real.exp L.re : ℂ) (tile L.re) ⊆ initialRegion L := by
  rintro z (rfl|hz)
  · have ha := Real.add_one_le_exp L.re
    refine ⟨by rw [Complex.ofReal_re]; linarith,?_,?_,?_⟩
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),h.radius]
    · intro he
      have hh := congrArg Complex.im he
      simp only [Complex.ofReal_im] at hh
      linarith [h.pos]
    · intro he
      have hh := congrArg Complex.im he
      change 0 = - L.im at hh
      linarith [h.pos]
  · have hn : ‖z‖ < ‖L‖ := h.radius.symm ▸ hz.2
    exact ⟨hz.1,hn.le,fun he => hn.ne (congrArg norm he),
      fun he => hn.ne ((congrArg norm he).trans (norm_star _))⟩

/-- The precise initial-region hypotheses from the classical construction
suffice for the real application. -/
theorem isUnivalentAbel_of_initialRegion {A : ℝ → ℝ}
    (han : ∀ x, AnalyticAt ℝ A x) (hn : A 1 = 0)
    (ha : ∀ x, A (Real.exp x) = A x + 1) (hL : IsUpperFixed L)
    {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (hi : InjOn F (initialRegion L)) (hr : ∀ x : ℝ, F x = A x) :
    IsUnivalentAbel A := by
  have hi' := hL.subset_initialRegion
  exact ⟨han,hn,ha,L.re,F,hL.re.pos,
    hf.mono ((subset_insert _ _).trans hi'),hi.mono hi',hr⟩

end Short.Kneser
