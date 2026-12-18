import Short.KneserReal

/-! The two real ends of the initial region meet after one exponential
step. Univalence on the region alone does not give local injectivity
at an end. We rule out a branch there by using both the one-sided
complex univalence and the real crossing. -/

noncomputable section

namespace Short.Kneser
open Set Function Filter
open scoped Topology

private def polar (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem bad_rays {n : ℕ} (hn : 2 < n) :
    ∃ u v : ℂ, 0 < u.re ∧ 0 < v.re ∧ u ≠ v ∧ u^n = v^n := by
  let q := Real.pi / n
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < q := by unfold q; positivity
  have hu : q < Real.pi / 2 := by
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hn'
  have hc : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo ⟨by linarith,hu⟩
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hp (by linarith)
  have hr (x : ℝ) : (polar x).re = Real.cos x := by simp [polar,Complex.exp_re]
  have hi (x : ℝ) : (polar x).im = Real.sin x := by simp [polar,Complex.exp_im]
  refine ⟨polar q, polar (-q), by rwa [hr],by rwa [hr,Real.cos_neg],?_,?_⟩
  · intro h
    have hh := congrArg Complex.im h
    rw [hi,hi,Real.sin_neg] at hh
    linarith
  have he (x : ℝ) : polar x ^ n = polar (n*x) := by
    unfold polar
    rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  have heq : n * q = Real.pi := mul_div_cancel₀ _ (ne_of_gt (by linarith))
  rw [he, he, mul_neg,heq]
  exact Complex.ext (by simp [hr]) (by simp [hi])

/-- An analytic map univalent on a right half-disk can have order
at most two at the center. -/
theorem order_le_two {f : ℂ → ℂ} {z : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 z) (hi : InjOn f (U ∩ {w | z.re ≤ w.re}))
    {n : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hnz : g z ≠ 0)
    (heq : ∀ᶠ w in 𝓝 z, f w - f z = (w - z)^n * g w) :
    n ≤ 2 := by
  by_contra hh
  have hn : n ≠ 0 := by omega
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
  have lift (q : ℂ) (hq : 0 < q.re) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w ∈ U ∩ {w | z.re ≤ w.re},
        p w = (t : ℂ) * q ∧ f w = f z + p w ^ n * g z := by
    let V := {w ∈ U | f w = f z + p w ^ n * g z ∧ 0 < (q / b w).re}
    have hc : ContinuousAt (fun w => (q / b w).re) z :=
      Complex.continuous_re.continuousAt.comp
        (continuousAt_const.div hb.continuousAt (by simp [hbz]))
    have hV : V ∈ 𝓝 z := Filter.Eventually.and hU (he.and
      (continuousAt_const.eventually_lt hc (by simpa [hbz] using hq)))
    have hpV : p '' V ∈ 𝓝 (0 : ℂ) := by
      rw [← hpz, ← hpa.hasStrictDerivAt.map_nhds_eq (by rw [hpd.deriv]; exact one_ne_zero)]
      exact image_mem_map hV
    have hc' : Continuous (fun t : ℝ => (t : ℂ) * q) :=
      Complex.continuous_ofReal.mul continuous_const
    have hv' : Tendsto (fun t : ℝ => (t : ℂ) * q) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hv'.eventually hpV, eventually_mem_nhdsWithin] with t ht ht'
    obtain ⟨w,hw,hew⟩ := ht
    refine ⟨w,⟨hw.1,?_⟩,hew, hw.2.1⟩
    have hbw : b w ≠ 0 := Complex.exp_ne_zero _
    have hw' : w - z = (t : ℂ) * (q / b w) := by
      rw [← mul_div_assoc, ← hew]
      exact (mul_div_cancel_right₀ _ hbw).symm
    have hwr := congrArg Complex.re hw'
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,sub_zero] at hwr
    change z.re ≤ w.re
    exact sub_nonneg.mp (hwr.symm ▸ (mul_nonneg (show 0 < t from ht').le hw.2.2.le))
  obtain ⟨u,v,hu,hv,huv,heuv⟩ := bad_rays (n:=n) (by omega)
  obtain ⟨t,⟨⟨x,hx,ex,hfx⟩,⟨y,hy,ey,hfy⟩⟩,ht⟩ :=
    (((lift u hu).and (lift v hv)).and eventually_mem_nhdsWithin).exists
  have hfxy : f x = f y := by rw [hfx,hfy,ex,ey,mul_pow,mul_pow,heuv]
  have hxyeq := hi hx hy hfxy
  rw [hxyeq,ey] at ex
  exact huv (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne') ex.symm)

/-- When the real restriction crosses its central value, order two is
also impossible. -/
theorem deriv_ne_zero_crossing {F : ℂ → ℂ} {x : ℝ} {U : Set ℂ}
    (hf : AnalyticAt ℂ F (x : ℂ)) (hU : U ∈ 𝓝 (x : ℂ))
    (hi : InjOn F (U ∩ {z | x ≤ z.re}))
    (hreal : ∀ y : ℝ, (F y).im = 0)
    (hlo : ∀ᶠ y : ℝ in 𝓝[<] x, (F y).re < (F x).re)
    (hup : ∀ᶠ y : ℝ in 𝓝[>] x, (F x).re < (F y).re) :
    deriv F (x : ℂ) ≠ 0 := by
  have ht := Complex.continuous_ofReal.tendsto x
  have hnc : ¬ ∀ᶠ w in 𝓝 (x : ℂ), F w - F x = 0 := by
    intro h
    obtain ⟨y,hy,he⟩ := (hup.and ((ht.eventually h).filter_mono nhdsWithin_le_nhds)).exists
    exact hy.ne (congrArg Complex.re (sub_eq_zero.mp he).symm)
  have han : AnalyticAt ℂ (fun w => F w - F x) (x : ℂ) := hf.sub analyticAt_const
  obtain ⟨n, g, hg, hnz, heq⟩ :=
    han.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnc
  simp only [smul_eq_mul] at heq
  have hn : n ≠ 0 := by
    intro h
    have hh := heq.self_of_nhds
    apply hnz
    simpa [h] using hh.symm
  have hn2 := order_le_two hU hi hg hnz heq
  have hn' : n ≠ 2 := by
    intro he
    have hr : ∀ᶠ y : ℝ in 𝓝 x, (F y).re - (F x).re = (y-x)^2 * (g y).re ∧
        (y-x)^2 * (g y).im = 0 := by
      filter_upwards [ht.eventually heq] with y hy
      change F (y : ℂ) - F (x : ℂ) = ((y : ℂ) - (x : ℂ))^n * g y at hy
      rw [he,← Complex.ofReal_sub,← Complex.ofReal_pow] at hy
      exact ⟨by simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero] using congrArg Complex.re hy,
        by simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,add_zero,hreal,sub_zero] using (congrArg Complex.im hy).symm⟩
    have tr : Tendsto (fun y : ℝ => (g y).re) (𝓝 x) (𝓝 (g x).re) :=
      (Complex.continuous_re.tendsto _).comp (hg.continuousAt.tendsto.comp ht)
    have ti : Tendsto (fun y : ℝ => (g y).im) (𝓝 x) (𝓝 (g x).im) :=
      (Complex.continuous_im.tendsto _).comp (hg.continuousAt.tendsto.comp ht)
    have hpos : ∀ᶠ y : ℝ in 𝓝[>] x, 0 ≤ (g y).re ∧ (g y).im = 0 := by
      filter_upwards [hr.filter_mono nhdsWithin_le_nhds, hup, eventually_mem_nhdsWithin]
        with y hy hu hyx
      have hp := sq_pos_of_pos (sub_pos.mpr (show x < y from hyx))
      exact ⟨by nlinarith [hy.1], (mul_eq_zero.mp hy.2).resolve_left hp.ne'⟩
    have hneg : ∀ᶠ y : ℝ in 𝓝[<] x, (g y).re ≤ 0 := by
      filter_upwards [hr.filter_mono nhdsWithin_le_nhds, hlo] with y hy hl
      nlinarith [hy.1, sq_nonneg (y-x)]
    apply hnz
    refine Complex.ext ?_ ?_
    · exact le_antisymm (le_of_tendsto (tr.mono_left nhdsWithin_le_nhds) hneg)
        (ge_of_tendsto (tr.mono_left nhdsWithin_le_nhds) (hpos.mono fun _ h => h.1))
    · exact tendsto_nhds_unique_of_eventuallyEq (ti.mono_left nhdsWithin_le_nhds)
        tendsto_const_nhds (hpos.mono fun _ h => h.2)
  have h1 : n = 1 := by omega
  have hh : F =ᶠ[𝓝 (x:ℂ)] fun w => F x + (w - x) * g w := by
    filter_upwards [heq] with w hw
    rw [h1, pow_one] at hw
    exact sub_eq_iff_eq_add'.mp hw
  have hd : HasDerivAt F (g x) (x : ℂ) := by
    simpa using ((((hasDerivAt_id (x:ℂ)).sub_const (x:ℂ)).fun_mul
      hg.differentiableAt.hasDerivAt).const_add (F x)).congr_of_eventuallyEq hh
  rw [hd.deriv]
  exact hnz

end Short.Kneser
