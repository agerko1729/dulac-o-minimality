import AbelFormalization.HermiteLemma
import Short.HermiteJet

noncomputable section

namespace AbelFormalization

open Set Filter Metric
open scoped Topology

variable {ι : Type*} [Fintype ι] {A : ℝ → ℝ} {m : ι → ℕ}
  {B X0 K K0 u0 ε Kr : ℝ} {branch : ℝ → ℂ → ℂ} {F : ℂ → ℂ}

private theorem expand_real {a q : ℝ} {B V : ℂ} {r : ℕ}
    (hq : 0 < q)
    (he : B = (↑q⁻¹ : ℂ)^r * ((a : ℂ) + ↑q⁻¹ * V)) :
    |q^r * B.re - a| = |V.re| / q := by
  rw [he,← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, one_mul,
    add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hq), ← div_eq_inv_mul]

private theorem scale_mem
    (H : FullHermiteLemmaSpec A B m X0 K K0 u0 ε Kr branch F)
    {u : ℝ} (hu : u0 < u) {δ : ι → ℂ} (hδ : δ ∈ hermiteNodeNeighborhood B) :
    (((u : ℂ),δ), (Real.exp (-u) : ℂ)) ∈ centralParameterDomain u0 ε B := by
  refine ⟨⟨⟨hu,by simpa using H.parameterRadius_pos⟩,hδ⟩,?_⟩
  simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using
    (Real.exp_lt_exp.mpr (neg_lt_neg hu)).trans H.exponentialScale_lt_radius

private theorem sum_cast (A : ℝ → ℝ) (u : ℝ) {d : ℕ} (r : Fin d) :
    (∑ j ∈ Finset.range (r.val+1+1), (signedStirling (r.val+1) j : ℂ) *
      ((iteratedDeriv j A u : ℝ) : ℂ)) = (stirJet A u r : ℂ) := by
  rw [stirJet_eq_sum, show r.val+1+1 = r.val+2 by omega]
  push_cast
  rfl

private theorem expand_scaled {a u : ℝ} {B V : ℂ} {r : ℕ}
    (he : B = (Real.exp (-u) : ℂ)^r * ((a : ℂ) + (Real.exp (-u) : ℂ) * V)) :
    |E u ^r * B.re - a| = |V.re| / E u := by
  rw [Real.exp_neg] at he
  exact expand_real (Real.exp_pos u) he

private theorem expand_sum {u : ℝ} {B V : ℂ} {d : ℕ} (r : Fin d)
    (he : B = (Real.exp (-u) : ℂ)^(r.val+1) *
      ((∑ j ∈ Finset.range (r.val + 1 + 1), (signedStirling (r.val + 1) j : ℂ) *
          ((iteratedDeriv j A u : ℝ) : ℂ)) +
          (Real.exp (-u) : ℂ) * V)) :
    |E u ^(r.val+1) * B.re - stirJet A u r| = |V.re| / E u := by
  rw [sum_cast] at he
  exact expand_scaled he

/-- The central expansion with ordinary exponential scale, on real centers. -/
theorem FullHermiteLemmaSpec.jet_bound
    (H : FullHermiteLemmaSpec A B m X0 K K0 u0 ε Kr branch F)
    {d : ℕ} (hd : d + 1 = totalMultiplicity m)
    {u : ℝ} (hu : u0 < u) {δ : ι → ℂ} (hδ : δ ∈ hermiteNodeNeighborhood B)
    (r : Fin d) :
    |E u ^ (r.val + 1) * (abelHermiteCoeff branch B m (E u) δ (r.val + 1)).re -
      stirJet A u r| ≤ Kr * (1 + u) / E u := by
  have hkd : r.val + 1 < totalMultiplicity m := by omega
  have hdom := scale_mem H hu hδ
  have hv := H.remainder_bound (r.val+1) hkd _ hdom
  simp only [Complex.ofReal_re] at hv
  have he := H.central_identity u hu δ hδ (r.val+1) (by omega) hkd
  rw [expand_sum r he]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans hv) (Real.exp_pos u).le

theorem FullHermiteLemmaSpec.jetEstimate
    (H : FullHermiteLemmaSpec A B m X0 K K0 u0 ε Kr branch F)
    {d : ℕ} (hd : d + 1 = totalMultiplicity m)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {δ : ℕ → ι → ℂ} (hδ : ∀ᶠ n in atTop, δ n ∈ hermiteNodeNeighborhood B) :
    jetEstimate A s (fun (r : Fin d) n =>
      (abelHermiteCoeff branch B m (s n) (δ n) (r.val + 1)).re) := by
  intro r
  refine ⟨Kr, ?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop (E u0)), hδ] with n hn hdn
  have hp : 0 < s n := (Real.exp_pos _).trans hn
  have hu : u0 < L (s n) := (Real.lt_log_iff_exp_lt hp).mpr hn
  simpa only [E_L hp] using H.jet_bound hd hu hdn r

end AbelFormalization
