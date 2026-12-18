import Short.UnivalenceSetup
noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology

/-- A critical point of a nonconstant holomorphic map has a second
nearby lift for every sufficiently close, different value. -/
theorem companion {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hnc' : ¬ ∀ᶠ w in 𝓝 z, f w = f z) (hcrit : deriv f z = 0)
    {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ v in 𝓝 z, f v ≠ f z → ∃ w ∈ U, w ≠ v ∧ f w = f v := by
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w - f z = 0 := by simpa [sub_eq_zero] using hnc'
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
  have h1 : n ≠ 1 := by
    intro h1
    have hd : HasDerivAt f (g z) z := by
      have hh : f =ᶠ[𝓝 z] (fun w => f z + p w * g z) := by
        filter_upwards [he] with w hw
        simpa [h1] using hw
      simpa using ((hpd.mul_const (g z)).const_add (f z)).congr_of_eventuallyEq hh
    exact hnz (hd.deriv.symm.trans hcrit)
  have hn2 : 1 < n := by omega
  let ξ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n hn
  let V := {w ∈ U | f w = f z + p w ^ n * g z}
  have hV : V ∈ 𝓝 z := Filter.Eventually.and hU he
  have hpV : p '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hpz, ← hpa.hasStrictDerivAt.map_nhds_eq (by rw [hpd.deriv]; exact one_ne_zero)]
    exact image_mem_map hV
  have hm : Tendsto (fun y : ℂ => p y * ξ) (𝓝 z) (𝓝 0) := by
    simpa [hpz] using hpa.continuousAt.tendsto.mul_const ξ
  filter_upwards [he,hm.eventually hpV] with v he ⟨w,hw,hew⟩ hvz
  refine ⟨w,hw.1,?_,?_⟩
  · intro eq
    have hpne : p v ≠ 0 := mul_ne_zero
      (sub_ne_zero.mpr (fun e => hvz (congrArg f e))) (Complex.exp_ne_zero _)
    have hh : p v * ξ = p v * 1 := by rw [← hew, eq, mul_one]
    exact hξ.ne_one hn2 (mul_left_cancel₀ hpne hh)
  · rw [hw.2,he,hew,mul_pow (p v) ξ,hξ.pow_eq_one,mul_one]

variable {L : ℂ} {F : ℂ → ℂ} {y : ℂ}

private theorem int_eventually {k : ℕ → ℤ} {b : ℝ}
    (hk : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 b)) :
    ∃ c, ∀ᶠ n in atTop, k n = c := by
  have hb : b ∈ Set.range ((↑) : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hk
      (Eventually.of_forall fun n => ⟨k n,rfl⟩)
  obtain ⟨c,rfl⟩ := hb
  have h : Tendsto k atTop (𝓝 c) :=
    Int.isClosedEmbedding_coe_real.isInducing.tendsto_nhds_iff.mpr hk
  exact ⟨c,h.eventually ((isOpen_discrete {c}).mem_nhds rfl)⟩

private theorem avoid_top
    (hu : Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop)
    {u : ℕ → ℂ} {z : ℂ} {b : ℝ}
    (hz : Tendsto u atTop (𝓝 z)) (hm : ∀ n, u n ∈ initialRegion L)
    (ht : Tendsto (fun n => (F (u n)).im) atTop (𝓝 b)) : z ≠ L := by
  intro e
  rw [e] at hz
  have h : Tendsto u atTop (𝓝[initialRegion L] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hm⟩
  obtain ⟨n,h1,h2⟩ := ((ht.eventually_lt_const (lt_add_one b)).and
    ((hu.comp h).eventually (eventually_gt_atTop (b+1)))).exists
  exact h1.asymm h2

/-- The half-open tile loses the limits on the circular edge. Lift those
limits by log to the straight edge of the next chart. -/
theorem EndMap.extract (H : EndMap L F)
    {t : ℕ → ℂ} {v : ℕ → ℂ × ℤ} (ht : Tendsto t atTop (𝓝 y))
    (hv : ∀ n, v n ∈ fiber L.re F (t n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p ∈ fiber L.re F y, ∃ u : ℕ → ℂ,
      Tendsto u atTop (𝓝 p.1) ∧ ∀ᶠ n in atTop, v (φ n) = foldPoint L.re p.2 (u n) := by
  have hb (n : ℕ) : (v n).1 ∈ closedBall 0 ‖L‖ := by
    rw [mem_closedBall,dist_zero_right,H.pt.radius]
    exact (hv n).1.2.le
  obtain ⟨z,hz,φ,hφ,hz'⟩ := (isCompact_closedBall 0 ‖L‖).tendsto_subseq hb
  let u := fun n => (v (φ n)).1
  let k := fun n => (v (φ n)).2
  change Tendsto u atTop (𝓝 z) at hz'
  have hm (n : ℕ) : u n ∈ initialRegion L := H.pt.tile_subset (hv (φ n)).1
  have ht' : Tendsto (fun n => F (u n) + ↑(k n)) atTop (𝓝 y) :=
    (ht.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun n => (hv (φ n)).2.symm)
  have hi : Tendsto (fun n => (F (u n)).im) atTop (𝓝 y.im) := by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto y).comp ht'
  have hl : z ≠ L := avoid_top H.top hz' hm hi
  have hl' : z ≠ star L := by
    have hsc : Tendsto (fun n => star (u n)) atTop (𝓝 (star z)) :=
      (continuous_star.tendsto z).comp hz'
    have hsi : Tendsto (fun n => (F (star (u n))).im) atTop (𝓝 (-y.im)) := by
      refine hi.neg.congr' (Eventually.of_forall ?_)
      intro n
      change -(F (u n)).im = (F (star (u n))).im
      rw [H.reflect _ (hm n)]
      rfl
    have hh := avoid_top H.top hsc (fun n => star_mem_initialRegion (hm n)) hsi
    intro e
    exact hh (by rw [e,star_star])
  have hre : L.re ≤ z.re := ge_of_tendsto ((Complex.continuous_re.tendsto z).comp hz')
    (Eventually.of_forall fun n => (hm n).1)
  have hnorm : ‖z‖ ≤ ‖L‖ := by simpa [mem_closedBall] using hz
  have hzH : z ∈ initialRegion L := ⟨hre,hnorm,hl,hl'⟩
  have hf := (H.analytic z hzH).continuousAt.tendsto.comp hz'
  have hk : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 (y - F z).re) := by
    simpa [Function.comp_def] using
      (Complex.continuous_re.tendsto (y - F z)).comp (ht'.sub hf)
  obtain ⟨c,hc⟩ := int_eventually hk
  have hc' : F z + c = y := tendsto_nhds_unique_of_eventuallyEq (hf.add_const _) ht'
    (hc.mono fun n hn => by simp only [hn,Function.comp_apply])
  refine ⟨φ,hφ,?_⟩
  rcases lt_or_eq_of_le hnorm with hlt | he
  · have hzt : z ∈ tile L.re := ⟨hre,H.pt.radius ▸ hlt⟩
    refine ⟨(z,c),⟨hzt,hc'⟩,u,hz',?_⟩
    filter_upwards [hc] with n hn
    change (u n, k n) = foldPoint L.re c (u n)
    rw [foldPoint,ite_eq_right (hm n).1.not_gt,hn]
  · obtain ⟨hzt,hzre⟩ := H.pt.log_edge hzH he
    have hf' := (H.seam _ hzt hzre).self_of_nhds
    rw [Complex.exp_log (H.pt.ne_zero_mem hzH)] at hf'
    have hc'' : F (Complex.log z) + ↑(c+1) = y := by
      rw [← hc',hf',Int.cast_add,Int.cast_one]
      ring
    have hlog : ContinuousAt Complex.log z :=
      continuousAt_clog (Or.inl (H.pt.re.pos.trans_le hre))
    refine ⟨(Complex.log z,c+1), ⟨hzt,hc''⟩, (fun n => Complex.log (u n)),
      hlog.tendsto.comp hz',?_⟩
    filter_upwards [hc] with n hn
    have hnz := H.pt.ne_zero_mem (hm n)
    have hlt : (Complex.log (u n)).re < L.re := by
      rw [Complex.log_re,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hnz)]
      exact (hv (φ n)).1.2
    change (u n,k n) = foldPoint L.re (c+1) (Complex.log (u n))
    rw [foldPoint,ite_eq_left hlt,Complex.exp_log hnz,add_sub_cancel_right,hn]

end Short.Kneser
