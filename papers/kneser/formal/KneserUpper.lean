import KneserHistoryQuestion
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Upper half-plane rigidity

Schwarz's lemma applied to a point and its translate by 1 shows that a
holomorphic map commuting with that translation can only increase height.
If its inverse is also holomorphic, the displacement is real and constant.
-/

noncomputable section
open Set Complex Metric Filter
open scoped Topology
namespace Short.Kneser.History
set_option autoImplicit false

lemma open_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

lemma connected_upper : IsConnected upper := by
  have h : Convex ℝ upper := (convex_Ioi (0 : ℝ)).linear_preimage imCLM.toLinearMap
  exact ⟨⟨I,by simp [upper]⟩,h.isPreconnected⟩

lemma upper_add {z : ℂ} (hz : z ∈ upper) (r : ℝ) : z + r ∈ upper := by
  simpa [upper] using hz

def diskMap (a z : ℂ) := (z - a) / (z - star a)

def planeMap (a z : ℂ) := (a - z * star a) / (1 - z)

variable {a z : ℂ}

lemma not_star (ha : a ∈ upper) (hz : z ∈ upper) : z - star a ≠ 0 := by
  intro h
  have e := congrArg im (sub_eq_zero.mp h)
  change z.im = -a.im at e
  linarith [show 0 < a.im from ha, show 0 < z.im from hz]

lemma diskMap_lt (ha : a ∈ upper) (hz : z ∈ upper) : ‖diskMap a z‖ < 1 := by
  rw [diskMap,norm_div,div_lt_one (norm_pos_iff.mpr (not_star ha hz))]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,star_def,conj_re,conj_im]
  nlinarith [mul_pos (show 0 < a.im from ha) (show 0 < z.im from hz)]

lemma one_sub_ne (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hz
  exact lt_irrefl _ hz

lemma planeMap_mem (ha : a ∈ upper) (hz : ‖z‖ < 1) : planeMap a z ∈ upper := by
  have he : (planeMap a z).im = a.im * (1-‖z‖^2) / normSq (1-z) := by
    simp only [planeMap,div_im,sub_im,sub_re,mul_im,mul_re,one_re,one_im,
      star_def,conj_re,conj_im,Complex.sq_norm,normSq_apply]
    ring
  change 0 < (planeMap a z).im
  rw [he]
  exact div_pos (mul_pos ha (by nlinarith [norm_nonneg z])) (normSq_pos.mpr (one_sub_ne hz))

lemma plane_disk (ha : a ∈ upper) (hz : z ∈ upper) : planeMap a (diskMap a z) = z := by
  rw [planeMap,div_eq_iff (one_sub_ne (diskMap_lt ha hz))]
  unfold diskMap
  have hn := not_star ha hz
  generalize star a = b at hn ⊢
  field_simp
  ring

lemma disk_plane (ha : a ∈ upper) (hz : ‖z‖ < 1) : diskMap a (planeMap a z) = z := by
  rw [diskMap,div_eq_iff (not_star ha (planeMap_mem ha hz))]
  unfold planeMap
  field_simp [one_sub_ne hz]
  ring

lemma disk_diff (ha : a ∈ upper) (hz : z ∈ upper) : DifferentiableAt ℂ (diskMap a) z :=
  (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) (not_star ha hz)

lemma plane_diff (a : ℂ) (hz : ‖z‖ < 1) : DifferentiableAt ℂ (planeMap a) z :=
  ((differentiableAt_id.mul_const _).const_sub _).div (differentiableAt_id.const_sub _) (one_sub_ne hz)

def onDisk (f : ℂ → ℂ) (a z : ℂ) := diskMap (f a) (f (planeMap a z))

lemma onDisk_data {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f upper) (hm : MapsTo f upper upper)
    (ha : a ∈ upper) : DifferentiableOn ℂ (onDisk f a) (ball 0 1) ∧
    MapsTo (onDisk f a) (ball 0 1) (closedBall 0 1) ∧ onDisk f a 0 = 0 := by
  refine ⟨fun z hz => ?_,fun z hz => ?_,by simp [onDisk,diskMap,planeMap]⟩
  · have hw := planeMap_mem ha (mem_ball_zero_iff.mp hz)
    exact ((disk_diff (hm ha) (hm hw)).comp z
      ((hf _ hw).differentiableAt.comp z (plane_diff a (mem_ball_zero_iff.mp hz)))).differentiableWithinAt
  · exact mem_closedBall_zero_iff.mpr
      (diskMap_lt (hm ha) (hm (planeMap_mem ha (mem_ball_zero_iff.mp hz)))).le

lemma pick {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f upper) (hm : MapsTo f upper upper)
    (ha : a ∈ upper) (hz : z ∈ upper) :
    ‖diskMap (f a) (f z)‖ ≤ ‖diskMap a z‖ := by
  obtain ⟨hd,hh,h₀⟩ := onDisk_data hf hm ha
  simpa only [onDisk,plane_disk ha hz] using
    norm_le_norm_of_mapsTo_ball hd hh h₀ (diskMap_lt ha hz)

lemma height {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f upper) (hm : MapsTo f upper upper)
    (he : ∀ z ∈ upper, f (z+1) = f z + 1) (hz : z ∈ upper) : z.im ≤ (f z).im := by
  have e := pick hf hm hz (show z+1 ∈ upper from upper_add hz 1)
  rw [he _ hz] at e
  simp only [diskMap,add_sub_cancel_left,norm_div,norm_one] at e
  have pos (w : ℂ) (hw : w ∈ upper) : 0 < ‖w+1-star w‖ :=
    norm_pos_iff.mpr (not_star hw (upper_add hw 1))
  have h := (div_le_div_iff₀ (pos _ (hm hz)) (pos z hz)).mp e
  simp only [one_mul] at h
  have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,add_re,add_im,one_re,one_im,
    star_def,conj_re,conj_im] at hh
  nlinarith [show 0 < z.im from hz, show 0 < (f z).im from hm hz]

lemma rigid {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f upper) (hm : MapsTo f upper upper)
    (he : ∀ z ∈ upper, f (z+1) = f z + 1)
    (hg : AnalyticOnNhd ℂ g upper) (hn : MapsTo g upper upper)
    (hl : ∀ z ∈ upper, g (f z) = z) (hr : ∀ z ∈ upper, f (g z) = z) :
    ∃ d : ℝ, ∀ z ∈ upper, f z = z + d := by
  have hs (z : ℂ) (hz : z ∈ upper) : g (z+1) = g z + 1 := by
    have h := hl (g z + 1) (upper_add (hn hz) 1)
    rwa [he _ (hn hz),hr _ hz] at h
  have hh (z : ℂ) (hz : z ∈ upper) : (f z - z).im = 0 := by
    have h := height hg hn hs (hm hz)
    rw [hl _ hz] at h
    exact sub_eq_zero.mpr (le_antisymm h (height hf hm he hz))
  obtain ⟨c,hc⟩ := (hf.sub analyticOnNhd_id).eq_const_of_im_eq_const hh open_upper connected_upper
  have hi : c.im = 0 := (congrArg im (hc I (by simp [upper]))).symm.trans (hh I (by simp [upper]))
  refine ⟨c.re,fun z hz => ?_⟩
  rw [show (c.re : ℂ) = c from Complex.ext rfl hi.symm]
  exact sub_eq_iff_eq_add'.mp (hc z hz)

end Short.Kneser.History
