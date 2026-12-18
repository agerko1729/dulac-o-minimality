import Short.KneserGeometry

noncomputable section
namespace Short.Kneser
open Set Filter Function
open scoped Topology

/-- A germ univalent separately on the closed left and right halves
cannot have a branch point. -/
theorem noncritical_two_sides {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {U : Set ℂ} (hU : U ∈ 𝓝 z)
    (hi : ∀ v ∈ U, v.re = z.re → ∀ w ∈ U, f v = f w → v = w) :
    deriv f z ≠ 0 := by
  have line {V : Set ℂ} (hV : V ∈ 𝓝 z) :
      ∃ v ∈ V, v.re = z.re ∧ v ≠ z := by
    let t := fun y : ℝ => z + (y : ℂ) * Complex.I
    have hc : Continuous t := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have ht : Tendsto t (𝓝[>] 0) (𝓝 z) := by simpa [t] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨y,hy,hp⟩ := ((ht.eventually hV).and eventually_mem_nhdsWithin).exists
    exact ⟨t y,hy,by simp [t],by simp [t, (show 0 < y from hp).ne']⟩
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w - f z = 0 := by
    intro h
    obtain ⟨v,⟨hv,he⟩,hv',hne⟩ := line (Filter.Eventually.and hU h)
    exact hne (hi v hv hv' z (mem_of_mem_nhds hU) (sub_eq_zero.mp he))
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
  have hm : Tendsto (fun y : ℂ => p y * ξ) (𝓝 z) (𝓝 0) := by
    simpa [hpz] using hpa.continuousAt.tendsto.mul_const ξ
  obtain ⟨v,⟨hv,⟨w,hw,hew⟩⟩,hr,hvz⟩ := line (Filter.Eventually.and hV (hm.eventually hpV))
  have he : f v = f w := by rw [hv.2, hw.2, hew, mul_pow (p v) ξ, hξ.pow_eq_one, mul_one]
  have eq := hi v hv.1 hr w hw.1 he
  have hpne : p v ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hvz) (Complex.exp_ne_zero _)
  have hh : p v * ξ = p v * 1 := by rw [← hew, ← eq, mul_one]
  exact hξ.ne_one hn2 (mul_left_cancel₀ hpne hh)

/-- Local hypotheses on the unwrapped Abel coordinate. -/
structure InitialMap (L : ℂ) (F : ℂ → ℂ) : Prop where
  pt : IsUpperFixed L
  analytic : AnalyticOnNhd ℂ F (initialRegion L)
  inj : InjOn F (initialRegion L)
  seam : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (Complex.exp w) = F w + 1

variable {L : ℂ} {F : ℂ → ℂ}

theorem star_mem_initialRegion {z : ℂ} (hz : z ∈ initialRegion L) :
    star z ∈ initialRegion L := by
  refine ⟨hz.1,?_,?_,?_⟩
  · rw [norm_star]; exact hz.2.1
  · intro e
    apply hz.2.2.2
    simpa only [star_star] using congrArg star e
  · intro e
    exact hz.2.2.1 (star_injective e)

theorem IsUpperFixed.tile_subset (h : IsUpperFixed L) : tile L.re ⊆ initialRegion L :=
  (subset_insert _ _).trans h.subset_initialRegion

theorem IsUpperFixed.exp_seam (h : IsUpperFixed L) {z : ℂ}
    (hz : z ∈ tile L.re) (hr : z.re = L.re) : Complex.exp z ∈ initialRegion L := by
  have he := h.re.exp_re hz hr
  refine ⟨he.le,?_,?_,?_⟩
  · rw [Complex.norm_exp,hr,h.radius]
  · exact fun e => he.ne' (congrArg Complex.re e)
  · exact fun e => he.ne' ((congrArg Complex.re e).trans (show (star L).re = L.re from rfl))

theorem IsUpperFixed.ne_zero_mem (h : IsUpperFixed L) {z : ℂ} (hz : z ∈ initialRegion L) :
    z ≠ 0 := by
  intro e
  have hpos := h.re.pos.trans_le hz.1
  rw [e] at hpos
  exact lt_irrefl _ hpos

theorem IsUpperFixed.log_edge (h : IsUpperFixed L) {z : ℂ}
    (hz : z ∈ initialRegion L) (hr : ‖z‖ = ‖L‖) :
    Complex.log z ∈ tile L.re ∧ (Complex.log z).re = L.re := by
  have hs : L.re < z.re := by
    rcases eq_or_lt_of_le hz.1 with he | hs
    · have hh := congrArg (fun x : ℝ => x^2) hr
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,he] at hh
      have hf : (z.im - L.im) * (z.im + L.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with hi | hi
      · exact (hz.2.2.1 (Complex.ext he.symm (sub_eq_zero.mp hi))).elim
      · have eq : z = star L := Complex.ext he.symm (show z.im = - L.im by linarith)
        exact (hz.2.2.2 eq).elim
    · exact hs
  let u := Complex.log z
  have hu : u.re = L.re := by rw [show u = Complex.log z from rfl, Complex.log_re,hr,h.radius,Real.log_exp]
  have hc : Real.cos L.im < Real.cos |u.im| := by
    rw [Real.cos_abs]
    apply (mul_lt_mul_iff_right₀ (Real.exp_pos L.re)).mp
    have hu' : Real.exp L.re * Real.cos u.im = z.re := by
      rw [← hu, ← Complex.exp_re]
      exact congrArg Complex.re (Complex.exp_log (h.ne_zero_mem hz))
    rw [hu',← Complex.exp_re,h.fixed]
    exact hs
  have huim : |u.im| < L.im := by
    by_contra! hm
    have hπ : |u.im| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le,Complex.log_im_le_pi _⟩
    exact hc.not_ge (Real.strictAntiOn_cos.antitoneOn ⟨h.pos.le,h.lt_pi.le⟩
      ⟨abs_nonneg _,hπ⟩ hm)
  refine ⟨⟨hu.ge,?_⟩,hu⟩
  have hlt : ‖u‖^2 < ‖L‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hu]
    nlinarith [abs_nonneg u.im,sq_abs u.im]
  rw [← h.radius]
  change ‖u‖ < ‖L‖
  nlinarith [norm_nonneg u,norm_nonneg L]

theorem InitialMap.near (H : InitialMap L F)
    {z : ℂ} (hz : z ∈ tile L.re) :
    ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp L.re ∧
      (w.re ≤ L.re → Complex.exp w ∈ initialRegion L ∧ F (Complex.exp w) = F w + 1) := by
  have hb : ∀ᶠ w in 𝓝 z, ‖w‖ < Real.exp L.re :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hz.2
  rcases eq_or_lt_of_le hz.1 with he | hlt
  · have hh := H.pt.re.exp_re hz he.symm
    have hq : ∀ᶠ w in 𝓝 z, L.re < (Complex.exp w).re :=
      continuousAt_const.eventually_lt
        (Complex.continuous_re.comp Complex.continuous_exp).continuousAt hh
    filter_upwards [hb, hq, H.seam z hz he.symm] with w hw hq' hF'
    refine ⟨hw, fun hwa => ⟨⟨hq'.le, ?_, ?_, ?_⟩, hF'⟩⟩
    · rwa [Complex.norm_exp,H.pt.radius,Real.exp_le_exp]
    · exact fun e => hq'.ne' (congrArg Complex.re e)
    · exact fun e => hq'.ne' ((congrArg Complex.re e).trans (show (star L).re = L.re from rfl))
  · have hq : ∀ᶠ w in 𝓝 z, L.re < w.re :=
      continuousAt_const.eventually_lt Complex.continuous_re.continuousAt hlt
    filter_upwards [hb, hq] with w hw hq'
    exact ⟨hw, fun hwa => (hq'.not_ge hwa).elim⟩

theorem InitialMap.regular (H : InitialMap L F) {z : ℂ} (hz : z ∈ tile L.re) :
    deriv F z ≠ 0 := by
  have han := H.analytic z (H.pt.tile_subset hz)
  rcases eq_or_lt_of_le hz.1 with hr|hr
  · let U := {w : ℂ | ‖w‖ < Real.exp L.re ∧
      (w.re ≤ L.re → Complex.exp w ∈ initialRegion L ∧ F (Complex.exp w) = F w + 1)}
    have hU : U ∈ 𝓝 z := H.near hz
    apply noncritical_two_sides han hU
    intro v hv hvz w hw eq
    have hr' := hvz.trans hr.symm
    rcases le_total w.re L.re with hleft|hright
    · have hv' := hv.2 hr'.le
      have hw' := hw.2 hleft
      have h' := H.inj hv'.1 hw'.1 (by rw [hv'.2,hw'.2,eq])
      have hπ (x : ℂ) (hx : x ∈ U) : -Real.pi < x.im ∧ x.im < Real.pi :=
        abs_lt.mp ((Complex.abs_im_le_norm x).trans_lt (hx.1.trans H.pt.re.exp_lt_pi))
      exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
        (hπ v hv).1 (hπ v hv).2.le (hπ w hw).1 (hπ w hw).2.le h'
    · exact H.inj (H.pt.tile_subset ⟨hr'.ge,hv.1⟩) (H.pt.tile_subset ⟨hright,hw.1⟩) eq
  · have ht : tile L.re ∈ 𝓝 z := by
      filter_upwards [H.near hz, continuousAt_const.eventually_lt
        Complex.continuous_re.continuousAt hr] with w hw hlt
      exact ⟨hlt.le,hw.1⟩
    exact deriv_ne_zero_of_locally_inj han ht (H.inj.mono H.pt.tile_subset)

end Short.Kneser
