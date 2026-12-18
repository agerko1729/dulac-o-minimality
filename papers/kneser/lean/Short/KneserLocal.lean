import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace Short.Kneser

open Set Function Filter
open scoped Topology


/-- A locally injective analytic map of one complex variable is unramified. -/
theorem deriv_ne_zero_of_locally_inj {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {U : Set ℂ} (hU : U ∈ 𝓝 z) (hi : InjOn f U) :
    deriv f z ≠ 0 := by
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w - f z = 0 := by
    intro h
    have hh : ∀ᶠ w in 𝓝[≠] z, w ∈ U ∧ f w - f z = 0 :=
      (Filter.Eventually.and hU h).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, ⟨hu, he⟩, hn⟩ := (hh.and eventually_mem_nhdsWithin).exists
    exact hn (hi hu (mem_of_mem_nhds hU) (sub_eq_zero.mp he))
  have han : AnalyticAt ℂ (fun w => f w - f z) z := hf.sub analyticAt_const
  obtain ⟨n, g, hg, hnz, heq⟩ :=
    han.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnc
  simp only [smul_eq_mul] at heq
  have hn : n ≠ 0 := by
    intro h
    have hh := heq.self_of_nhds
    apply hnz
    simpa [h] using hh.symm
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let b : ℂ → ℂ := fun w => Complex.exp (Complex.log (g w / g z) / n)
  have hb : AnalyticAt ℂ b z := by
    exact ((hg.div_const.clog (by simp [hnz])).div_const).cexp'
  have hbz : b z = 1 := by simp [b, hnz]
  let p : ℂ → ℂ := fun w => (w - z) * b w
  have hpz : p z = 0 := by simp [p]
  have hpa : AnalyticAt ℂ p z := (analyticAt_id.sub analyticAt_const).mul hb
  have hpd : HasDerivAt p 1 z := by
    simpa [p, hbz] using ((hasDerivAt_id z).sub_const z).fun_mul hb.differentiableAt.hasDerivAt
  have he : ∀ᶠ w in 𝓝 z, f w = f z + p w ^ n * g z := by
    filter_upwards [heq, hg.continuousAt.eventually_ne hnz] with w hw hgw
    have hbpow : b w ^ n = g w / g z := by
      rw [show b w = Complex.exp (Complex.log (g w / g z) / n) from rfl,
          ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn',
          Complex.exp_log (div_ne_zero hgw hnz)]
    rw [show p w = (w - z) * b w from rfl, mul_pow, hbpow, mul_assoc, div_mul_cancel₀ _ hnz, ← hw]
    ring
  suffices h1 : n = 1 by
    have hd : HasDerivAt f (g z) z := by
      have hh : f =ᶠ[𝓝 z] (fun w => f z + p w * g z) := by
        filter_upwards [he] with w hw
        simpa [h1] using hw
      simpa using ((hpd.mul_const (g z)).const_add (f z)).congr_of_eventuallyEq hh
    rw [hd.deriv]
    exact hnz
  by_contra h1
  have hn2 : 1 < n := by omega
  let ξ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n hn
  let V := {w ∈ U | f w = f z + p w ^ n * g z}
  have hV : V ∈ 𝓝 z := Filter.Eventually.and hU he
  have hpV : p '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hpz, ← hpa.hasStrictDerivAt.map_nhds_eq (by rw [hpd.deriv]; exact one_ne_zero)]
    exact image_mem_map hV
  have hm : Tendsto (fun y : ℂ => y * ξ) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℂ => y * ξ) := continuous_id.mul continuous_const
    simpa using hc.tendsto 0
  have hy : ∀ᶠ y : ℂ in 𝓝[≠] 0, y ∈ p '' V ∧ y * ξ ∈ p '' V :=
    (Filter.Eventually.and hpV (hm.eventually hpV)).filter_mono nhdsWithin_le_nhds
  obtain ⟨y, ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩, hyn⟩ := (hy.and eventually_mem_nhdsWithin).exists
  have huve : f u = f v := by
    rw [hu.2, hv.2, eu, ev, mul_pow, hξ.pow_eq_one, mul_one]
  have huv := hi hu.1 hv.1 huve
  have hh : y * ξ = y * 1 := by rw [← ev, ← huv, eu, mul_one]
  exact hξ.ne_one hn2 (mul_left_cancel₀ hyn hh)

end Short.Kneser
