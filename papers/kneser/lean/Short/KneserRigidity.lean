import Short.KneserLocal

noncomputable section

namespace Short.Kneser

open Set Function Filter Bornology
open scoped Topology

/-- An entire self-homeomorphism fixing the nonnegative integers is
the identity. Declare the value at infinity by properness and
apply the identity theorem at infinity. -/
theorem rigid (W : ℂ ≃ₜ ℂ) (hW : Differentiable ℂ W)
    (hn : ∀ n : ℕ, W n = n) : ∀ x, W x = x := by
  have h0 : W 0 = 0 := by simpa using hn 0
  have hi {z : ℂ} (hz : z ≠ 0) : W z ≠ 0 :=
    fun hh => hz (W.injective (hh.trans h0.symm))
  let f : ℂ → ℂ := fun z => (W z⁻¹)⁻¹
  have hd {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ f z := by
    exact ((hW z⁻¹).comp z (differentiableAt_id.inv hz)).inv (hi (inv_ne_zero hz))
  have hc : ContinuousAt f 0 := by
    have hproper : Tendsto W (cobounded ℂ) (cobounded ℂ) := by
      rw [Metric.cobounded_eq_cocompact]
      exact W.isClosedEmbedding.tendsto_cocompact
    have ht : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (hproper.comp tendsto_inv₀_nhdsNE_zero)
    have hh : ContinuousWithinAt f {0}ᶜ 0 := by simpa [ContinuousWithinAt, f, h0] using ht
    exact continuousWithinAt_compl_self.mp hh
  have hd0 : AnalyticAt ℂ f 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_mem_nhdsWithin.mono (fun z hz => hd hz)) hc
  have hdiff : Differentiable ℂ f := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact hd0.differentiableAt
    · exact hd hz
  have ha : AnalyticOnNhd ℂ f univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hlim : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝[≠] 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simpa using (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    exact tendsto_inv₀_cobounded'.comp hh
  have heq : ∃ᶠ z : ℂ in 𝓝[≠] 0, f z = id z := by
    apply hlim.frequently
    exact Filter.Frequently.of_forall (fun n => by simp [f, hn])
  have he := ha.eq_of_frequently_eq analyticOnNhd_id heq
  intro x
  have hx := congrFun he x⁻¹
  simpa [f] using hx

end Short.Kneser
