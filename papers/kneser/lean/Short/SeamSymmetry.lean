import Short.SeamExtend
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
It suffices to solve the integral equation continuously on the line.
The equation itself gives a holomorphic density near every inner point
of the line. Symmetrizing the density and the resulting map together
gives a map real on the real axis.
-/

noncomputable section
namespace Short.Kneser.Seam
open Set Filter Complex MeasureTheory
open scoped Topology
set_option autoImplicit false

variable {L w : ℂ} {g : ℂ → ℂ}

def liftDensity (L : ℂ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w.im ∈ Ioo (-L.im) L.im then 1 + op L g w else g w

theorem liftDensity_on
    (he : ∀ t ∈ Ioo (-L.im) L.im, g (u L t) = 1 + op L g (u L t))
    (t : ℝ) : liftDensity L g (u L t) = g (u L t) := by
  unfold liftDensity
  rw [u_im]
  split_ifs with ht
  · exact (he t ht).symm
  · rfl

theorem liftDensity_analytic (hL : IsUpperFixed L)
    (hc : ContinuousOn (fun t ↦ g (u L t)) (Icc (-L.im) L.im))
    (t : ℝ) (ht : t ∈ Ioo (-L.im) L.im) : AnalyticAt ℂ (liftDensity L g) (u L t) := by
  have ha : AnalyticAt ℂ (fun z ↦ 1 + op L g z) (u L t) :=
    analyticAt_const.add (op_an hL hc ht)
  apply ha.congr
  filter_upwards [(continuous_im.tendsto (u L t)).eventually (Ioo_mem_nhds ht.1 ht.2)] with z hz
  change z.im ∈ Ioo (-L.im) L.im at hz
  rw [liftDensity, ite_eq_left hz]

theorem unsymmetrized (hL : IsUpperFixed L)
    (hc : ContinuousOn (fun t ↦ g (u L t)) (Icc (-L.im) L.im))
    (he : ∀ t ∈ Ioo (-L.im) L.im, g (u L t) = 1 + op L g (u L t)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (initialRegion L) ∧
      (∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (exp z) = F z + 1) ∧
      EqOn F (transform L g) (interiorTile L) := by
  have hc' : ContinuousOn (fun t ↦ liftDensity L g (u L t)) (Icc (-L.im) L.im) := by
    simpa only [liftDensity_on he] using hc
  refine ⟨extended L (liftDensity L g), extended_an hL hc' (liftDensity_analytic hL hc), ?_, ?_⟩
  · intro z hr hn
    have ht := u_Ioo_of hL hr hn
    have hj := extended_jump hL hc' ht
    have ho : op L (liftDensity L g) = op L g := by
      funext q
      simp only [op, liftDensity_on he]
    rw [ho, liftDensity_on he, he _ ht, add_sub_cancel_right, u_im_eq hr] at hj
    exact sub_eq_iff_eq_add'.mp hj
  · intro z hz
    rw [extended_interior hz]
    simp only [transform, liftDensity_on he]

def mirror (g : ℂ → ℂ) (z : ℂ) : ℂ := star (g (star z))
def symmetrize (g : ℂ → ℂ) (z : ℂ) : ℂ := (g z + mirror g z) / 2

theorem u_star (L : ℂ) (t : ℝ) : star (u L t) = u L (-t) := rfl

theorem mirror_cont (hc : ContinuousOn (fun t ↦ g (u L t)) (Icc (-L.im) L.im)) :
    ContinuousOn (fun t ↦ mirror g (u L t)) (Icc (-L.im) L.im) := by
  have hn : MapsTo (fun t : ℝ ↦ -t) (Icc (-L.im) L.im) (Icc (-L.im) L.im) := by
    intro t ht
    constructor <;> dsimp <;> linarith [ht.1,ht.2]
  exact (hc.comp continuous_neg.continuousOn hn).star

theorem mirror_an (ha : AnalyticOnNhd ℂ g (initialRegion L)) :
    AnalyticOnNhd ℂ (mirror g) (initialRegion L) := by
  intro z hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have he := (ha _ (star_mem_initialRegion hz)).eventually_analyticAt
  filter_upwards [(continuous_star.tendsto z).eventually he] with y hy
  have hd := hy.differentiableAt.conj_conj
  change DifferentiableAt ℂ (mirror g) (star (star y)) at hd
  rwa [star_star] at hd

theorem avg_mirror (k : ℝ → ℂ) :
    avg L (fun t ↦ star (k (-t))) = star (avg L k) := by
  unfold avg
  rw [intervalIntegral.integral_comp_neg (fun t ↦ star (k t)), neg_neg]
  simp only [intervalIntegral, star_def, integral_conj, map_sub, map_mul, map_inv₀, conj_ofReal]

theorem transform_mirror (w : ℂ) :
    transform L (mirror g) w = mirror (transform L g) w := by
  unfold mirror transform
  rw [← avg_mirror]
  apply congrArg _
  funext t
  have he : (starRingEnd ℂ) (u L (-t)) = u L t := by rw [← star_def, u_star, neg_neg]
  simp only [u_star, star_def, map_mul, map_add, map_sub, map_div₀, map_inv₀,
    ← exp_conj, he, conj_conj]

theorem transform_symmetrize (hL : IsUpperFixed L)
    (hc : ContinuousOn (fun t ↦ g (u L t)) (Icc (-L.im) L.im))
    (hw : w ∈ interiorTile L) : transform L (symmetrize g) w = symmetrize (transform L g) w := by
  let A (f : ℂ → ℂ) (t : ℝ) := f (u L t) *
    ((u L t-w)⁻¹ + exp (u L t) / (exp (u L t)-w))
  have hi (f : ℂ → ℂ) (hf : ContinuousOn (fun t ↦ f (u L t)) (Icc (-L.im) L.im)) :
      IntervalIntegrable (A f) volume (-L.im) L.im := by
    have he : A f = lineTerm L f w + arcTerm L f w := funext fun t ↦ mul_add _ _ _
    rw [he]
    exact (line_int hL hf hw.1.ne').add (arc_int hL hf (fun _ _ ↦ arc_distinct hL hw.2))
  have heq : A (symmetrize g) = (fun t ↦ (A g t + A (mirror g) t) / 2) := by
    funext t
    dsimp [A,symmetrize]
    ring
  change _ = (transform L g w + mirror (transform L g) w) / 2
  rw [← transform_mirror]
  change avg L (A (symmetrize g)) = (avg L (A g) + avg L (A (mirror g))) / 2
  rw [heq]
  unfold avg
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi g hc)
    (hi (mirror g) (mirror_cont hc))]
  ring

theorem exists_extension (hL : IsUpperFixed L)
    (hg : ContinuousOn (fun t ↦ g (u L t)) (Icc (-L.im) L.im))
    (he : ∀ t ∈ Ioo (-L.im) L.im, g (u L t) = 1 + op L g (u L t))
    (hl : 0 < (g L).re) (hr : 0 < (g (star L)).re) :
    ∃ f F : ℂ → ℂ, ContinuousOn (fun t ↦ f (u L t)) (Icc (-L.im) L.im) ∧
      0 < (f L).re ∧ AnalyticOnNhd ℂ F (initialRegion L) ∧
      (∀ z : ℂ, z.re = L.re → ‖z‖ < ‖L‖ → F (exp z) = F z + 1) ∧
      (∀ x ∈ Icc L.re (Real.exp L.re), (F x).im = 0) ∧
      EqOn F (transform L f) (interiorTile L) := by
  obtain ⟨F,hA,hF,hi⟩ := unsymmetrized hL hg he
  refine ⟨symmetrize g, symmetrize F, (hg.add (mirror_cont hg)).div_const _, ?_, ?_, ?_, ?_, ?_⟩
  · simp [symmetrize, mirror]
    exact add_pos hl hr
  · exact fun z hz ↦ ((hA z hz).add (mirror_an hA z hz)).div_const
  · intro z hz hn
    have he' := hF (star z) (by simpa using hz) (by simpa using hn)
    unfold symmetrize mirror
    rw [hF z hz hn, show star (exp z) = exp (star z) from (exp_conj z).symm,
      he', star_add, star_one]
    ring
  · intro x _
    simp [symmetrize, mirror]
  · intro w hw
    have ht : star w ∈ interiorTile L := by simpa [interiorTile] using hw
    rw [transform_symmetrize hL hg hw]
    unfold symmetrize mirror
    rw [hi hw,hi ht]

end Short.Kneser.Seam
