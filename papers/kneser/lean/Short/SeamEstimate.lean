import Short.SeamCancel
import Short.ConeKernel

noncomputable section
namespace Short.Kneser.Seam
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {g : ℂ → ℂ} {y : ℝ}

/-- The kernel concentrates at the fixed vertex. Away from that vertex
the two Cauchy kernels cancel. -/
theorem endpoint_estimate (pt : IsUpperFixed L) (hg : Continuous g)
    (hy : y ∈ Icc (-L.im) L.im) (hf : exp (u L y) = u L y)
    {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ x in 𝓝 y, ∀ t ∈ Icc (-L.im) L.im, x ∈ Ioo (-L.im) L.im →
      ‖(g (u L t) - g (u L y)) * K (u L t) (u L x)‖ ≤
        ε + ε*(5/3) * (K (u L t) (u L x)).re := by
  let P := fun (x t : ℝ) => t ∈ Icc (-L.im) L.im → x ∈ Ioo (-L.im) L.im →
    ‖(g (u L t) - g (u L y)) * K (u L t) (u L x)‖ ≤
      ε + ε*(5/3) * (K (u L t) (u L x)).re
  have hc : Continuous (fun p : ℝ × ℝ => g (u L p.2) - g (u L y)) :=
    ((hg.comp (u_cont L)).comp continuous_snd).sub continuous_const
  have he (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) :
      ∀ᶠ p : ℝ × ℝ in 𝓝 (y,t), P p.1 p.2 := by
    by_cases h : t = y
    · subst t
      have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (y,y), ‖g (u L p.2) - g (u L y)‖ < ε :=
        hc.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hp)
      filter_upwards [hs] with p hs h₁ h₂
      rw [norm_mul,mul_assoc]
      exact (mul_le_mul hs.le (K_bound pt h₂ h₁) (norm_nonneg _) hp.le).trans
        (le_add_of_nonneg_left hp.le)
    obtain ⟨hK,hz⟩ := kernel_off_end pt ht hy hf h
    have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (y,t),
        ‖(g (u L p.2) - g (u L y)) * K (u L p.2) (u L p.1)‖ < ε :=
      (hc.continuousAt.mul hK).norm.eventually_lt continuousAt_const (by simpa [hz] using hp)
    filter_upwards [hs] with p hs h₁ h₂
    rw [mul_assoc]
    exact hs.le.trans (le_add_of_nonneg_right
      (mul_nonneg hp.le ((norm_nonneg _).trans (K_bound pt h₂ h₁))))
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (P:=P) he] with x hx t ht
  exact hx t ht ht


end Short.Kneser.Seam
