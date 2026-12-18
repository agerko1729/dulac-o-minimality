import Short.SeamEnd
import Short.TilingCollar

/-! Rescale around the vertex. Multiplication by a weight vanishing
on either seam cancels the loss in the interior estimate. -/
noncomputable section
namespace Short.Kneser.Seam
open Set Filter Function Metric
open scoped Topology

def qlog (r : ℝ) : ℝ := (-Real.log r)⁻¹

theorem qlog_zero : Tendsto qlog (𝓝[>] 0) (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem qlog_positive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < qlog r := by
  filter_upwards [eventually_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with r hr hs
  exact inv_pos.mpr (neg_pos.mpr (Real.log_neg hr hs))

def center (L : ℂ) (r : ℝ) (v : ℂ) : ℂ := L + r • v

variable {α : Type*} {l : Filter α} {r : α → ℝ} {v : α → ℂ}
  {w L c : ℂ} {F : ℂ → ℂ}

theorem center_lim (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun n => center L (r n) (v n)) l (𝓝 L) := by
  simpa [center] using ((hr.mono_right nhdsWithin_le_nhds).smul hv).const_add L

theorem norm_center (L : ℂ) {r : ℝ} (hr : 0 < r) (v : ℂ) :
    ‖center L r v - L‖ = r * ‖v‖ := by
  rw [center,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

theorem log_scale_lim (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w)) (hw : w ≠ 0) :
    Tendsto (fun n => qlog (r n) * (-Real.log ‖center L (r n) (v n)-L‖)) l (𝓝 1) := by
  have hq := qlog_zero.comp hr
  have hl := (Real.continuousAt_log (norm_ne_zero_iff.mpr hw)).tendsto.comp hv.norm
  have ht : Tendsto (fun n => 1 - qlog (r n) * Real.log ‖v n‖) l (𝓝 1) := by
    simpa only [zero_mul,sub_zero,comp_apply] using (hq.mul hl).const_sub 1
  apply ht.congr'
  filter_upwards [hr.eventually eventually_mem_nhdsWithin,hr.eventually qlog_positive,
    hv.eventually (eventually_ne_nhds hw)] with n hn hq hv
  have he : qlog (r n) * (-Real.log (r n)) = 1 :=
    inv_mul_cancel₀ (inv_pos.mp hq).ne'
  rw [norm_center L hn,Real.log_mul (show 0 < r n from hn).ne' (norm_ne_zero_iff.mpr hv),
    neg_add_rev,mul_add,he]
  ring

theorem EndBound.scaled {m X Y : α → ℝ} {M x y : ℝ}
    (hb : EndBound L F c) (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 w))
    (hw : w ≠ 0) (hm : Tendsto m l (𝓝 M)) (hX : Tendsto X l (𝓝 x))
    (hY : Tendsto Y l (𝓝 y))
    (hg : ∀ᶠ n in l, let z := center L (r n) (v n)
        m n = 0 ∨ 0 < m n ∧ z ∈ interiorTile L ∧
        m n * (‖z-L‖/(z.re-L.re)) ≤ X n ∧ m n * (‖z-L‖/(‖L‖-‖z‖)) ≤ Y n) :
    Tendsto (fun n => m n • (qlog (r n) • F (center L (r n) (v n)) - c)) l (𝓝 0) := by
  let z := fun n => center L (r n) (v n)
  let q := fun n => qlog (r n)
  let t := fun n => -Real.log ‖z n - L‖
  have hq : Tendsto q l (𝓝 0) := qlog_zero.comp hr
  have ht : Tendsto (fun n => q n * t n) l (𝓝 1) := log_scale_lim hr hv hw
  have hmain : Tendsto (fun n => (m n * q n) • (F (z n) - t n • c)) l (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let e := ε / (|M| + 1)
    have he : 0 < e := by dsimp [e]; positivity
    have hsmall : e * M < ε := by
      have hh : e * (|M| + 1) = ε := div_mul_cancel₀ _ (by positivity)
      rw [← hh]
      exact mul_lt_mul_of_pos_left ((le_abs_self M).trans_lt (lt_add_one _)) he
    obtain ⟨C,hC⟩ := hb e he
    have hnear := (center_lim (L:=L) hr hv).eventually (eventually_nhdsWithin_iff.mp hC)
    have hlim : Tendsto (fun n => e*m n*(q n*t n) + |C| * q n * (m n + X n + Y n)) l
        (𝓝 (e*M)) := by
      simpa only [mul_one,mul_zero,zero_mul,add_zero] using
        ((hm.const_mul e).mul ht).add ((hq.const_mul |C|).mul ((hm.add hX).add hY))
    filter_upwards [hg,hr.eventually qlog_positive,hnear,hlim.eventually_lt_const hsmall]
      with n hg hq hnear hlim
    rcases hg with hz|⟨hp,hi,hx,hy⟩
    · simpa [hz] using hε
    let a := ‖z n-L‖/((z n).re-L.re)
    let b := ‖z n-L‖/(‖L‖-‖z n‖)
    have ha : 0 ≤ a := div_nonneg (norm_nonneg _) (sub_nonneg.mpr hi.1.le)
    have hb' : 0 ≤ b := div_nonneg (norm_nonneg _) (sub_nonneg.mpr hi.2.le)
    have heq : ‖F (z n) - t n • c‖ ≤ e * t n + C * (1 + a + b) := by
      simpa only [t,neg_smul,sub_neg_eq_add,Complex.real_smul] using hnear hi
    have hu : m n + m n * a + m n * b ≤ m n + X n + Y n :=
      add_le_add (add_le_add le_rfl hx) hy
    change 0 < q n at hq
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hp hq)]
    calc
      _ ≤ (m n * q n) * (e * t n + C * (1 + a + b)) :=
        mul_le_mul_of_nonneg_left heq (mul_nonneg hp.le hq.le)
      _ ≤ (m n * q n) * (e * t n + |C| * (1 + a + b)) := by
        gcongr; exact le_abs_self _
      _ = e * m n * (q n * t n) + |C| * q n * (m n + m n * a + m n * b) := by ring
      _ ≤ e * m n * (q n * t n) + |C| * q n * (m n + X n + Y n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity))
      _ < ε := hlim
  have hrest : Tendsto (fun n => (m n * (q n * t n - 1)) • c) l (𝓝 0) := by
    simpa only [sub_self,mul_zero,zero_smul] using (hm.mul (ht.sub_const 1)).smul_const c
  have h := hmain.add hrest
  rw [zero_add] at h
  apply h.congr'
  refine Eventually.of_forall ?_
  intro n
  change (m n * q n) • (F (z n) - t n • c) + (m n * (q n * t n - 1)) • c =
    m n • (q n • F (z n) - c)
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end Short.Kneser.Seam
