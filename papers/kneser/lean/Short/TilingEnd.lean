import Short.TilingCollar
import Short.TilingFlat

/-! Divergence of the imaginary part at the upper vertex. -/

noncomputable section
namespace Short.Kneser
open Set Filter Complex
open scoped Topology
variable {L : ℂ} {F : ℂ → ℂ}

private theorem rescale_cluster (h : IsUpperFixed L) (x : ℕ → ℂ)
    (hx : ∀ n, x n ∈ initialRegion L) (ht : Tendsto x atTop (𝓝 L))
    {l : ℝ} (hi : Tendsto (fun n => (F (x n)).im) atTop (𝓝 l)) :
    ∃ (r : ℕ → ℝ) (v : ℕ → ℂ) (u : ℂ),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ u ∈ endRays L ∧
      Tendsto v atTop (𝓝 u) ∧
      Tendsto (fun n => (endExtension L F (L + r n • v n)).im) atTop (𝓝 l) := by
  let r := fun n => ‖x n-L‖
  let v := fun n => (r n)⁻¹ • (x n-L)
  have hr (n) : 0 < r n := norm_pos_iff.mpr (sub_ne_zero.mpr (hx n).2.2.1)
  have hv (n) : v n ∈ endRays L :=
    endRays_smul (h.rays_of_initial (hx n)) (inv_pos.mpr (hr n))
  have hvs (n) : v n ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr n))]
    exact inv_mul_cancel₀ (hr n).ne'
  have hr' : Tendsto r atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (ht.sub_const L).norm
  have he (n) : endExtension L F (L + r n • v n) = F (x n) := by
    dsimp only [v]
    rw [smul_smul,mul_inv_cancel₀ (hr n).ne',one_smul,add_sub_cancel]
    exact endExtension_eq (hx n).1 (hx n).2.1
  obtain ⟨u,hu,k,hk,hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hvs
  have hu' : u ∈ endRays L := by
    apply h.ray_of_re (by rintro rfl; simp at hu)
    · exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun n => (hv (k n)).1)
    · have hc : Continuous (fun z : ℂ => z.re * L.re + z.im * L.im) := by fun_prop
      exact le_of_tendsto (hc.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun n => (hv (k n)).2.2)
  refine ⟨r ∘ k,v ∘ k,u,fun n => hr (k n),hr'.comp hk.tendsto_atTop,hu',hlim,?_⟩
  simp only [Function.comp_apply, he]
  exact hi.comp hk.tendsto_atTop

/-- The rescalings contain two points with limiting directions in the wedge
whose Abel coordinates differ by one. -/
private theorem seam_gap (h : IsUpperFixed L)
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) :
    ∃ v : ℕ → ℂ, Tendsto v atTop (𝓝 (-I * L)) ∧
      ∀ᶠ n in atTop, endExtension L F (L + r n • v n) =
        endExtension L F (L + r n • (-I)) + 1 := by
  let x := fun n => L + r n • (-I)
  let v := fun n => -I * dslope exp L (x n)
  have hx : Tendsto x atTop (𝓝 L) := by
    simpa only [zero_smul,add_zero] using ((ht.smul_const (-I)).const_add L)
  have hy (n) : L + r n • v n = exp (x n) := by
    have hq := sub_smul_dslope exp L (x n)
    rw [h.fixed,show x n - L = r n • (-I) by simp [x], smul_assoc] at hq
    change r n • v n = exp (x n) - L at hq
    rw [hq,add_sub_cancel]
  refine ⟨v,?_,?_⟩
  · have hp : Tendsto (dslope exp L) (𝓝 L) (𝓝 L) := by
      have hd := hasDerivAt_exp L
      simpa only [dslope_same,hd.deriv,h.fixed] using
        (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
    exact (hp.comp hx).const_mul (-I)
  have hc := (hx.prodMk_nhds (show Tendsto (fun _ : ℕ => -I) atTop (𝓝 (-I)) from
    tendsto_const_nhds)).eventually (h.collar_near_ray h.ray_left)
  filter_upwards [hc] with n hc
  have hh : x n ∈ endCollar L := hc (r n) (hr n) rfl
  have hre : (x n).re = L.re := by simp [x]
  have hnorm : ‖x n‖ < ‖L‖ := hh.2.2.2.resolve_left hre.le.not_gt
  have ht' : x n ∈ tile L.re := ⟨hre.ge,h.radius ▸ hnorm⟩
  have hs := (he (x n) ht' hre).self_of_nhds
  have hc' : ‖exp (x n)‖ ≤ ‖L‖ := by rw [norm_exp,hre,h.radius]
  change endExtension L F (L + r n • v n) = endExtension L F (x n) + 1
  rw [hy, endExtension_eq hh.2.1.le hc',endExtension_eq hre.ge hnorm.le,hs]

/-- At the upper omitted fixed point the imaginary part diverges.
The argument uses only positivity, holomorphy and the edge identity. -/
theorem upper_end (h : IsUpperFixed L) (hf : AnalyticOnNhd ℂ F (initialRegion L))
    (he : ∀ z ∈ tile L.re, z.re = L.re → ∀ᶠ w in 𝓝 z, F (exp w) = F w + 1)
    (hup : ∀ z ∈ initialRegion L, 0 < z.im → 0 < (F z).im) :
    Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop := by
  by_contra hbad
  have hb : ∀ᶠ z in 𝓝[initialRegion L] L, 0 ≤ (F z).im := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt h.pos]
      with z hz hz'
    exact (hup z hz' hz).le
  obtain ⟨l,x,hx,hlim,hi,hl⟩ := lowest_cluster (fun z => (F z).im) hb hbad
  obtain ⟨r,v,u,hr,ht,hu,hv,hm⟩ := rescale_cluster h x hx hlim hi
  let f := fun (n : ℕ) (w : ℂ) => endExtension L F (L + r n • w)
  have hflat (b : ℕ → ℂ) {w : ℂ} (hw : w ∈ endRays L) (hb : Tendsto b atTop (𝓝 w)) :
      Tendsto (fun n => f n (b n) - f n (v n)) atTop (𝓝 0) := by
    refine sector_flat (endRays_connected L) f l ?_ v hu hv hm b hw hb
    intro a ha
    obtain ⟨R,hR,hgood⟩ := endExtension_scaled h hf he r hr ht ha
    exact ⟨R,hR,fun ε hε => hgood _ (hl ε hε)⟩
  obtain ⟨b,hb,hgap⟩ := seam_gap h he r hr ht
  have h₁ := hflat _ h.ray_right hb
  have h₂ := hflat (fun _ => -I) h.ray_left tendsto_const_nhds
  have hd : Tendsto (fun n => f n (b n) - f n (-I)) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_self] using h₁.sub h₂
  have heq : (fun n => f n (b n) - f n (-I)) =ᶠ[atTop] fun _ => 1 := by
    filter_upwards [hgap] with n hn
    change f n (b n) = f n (-I) + 1 at hn
    rw [hn,add_sub_cancel_left]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hd.congr' heq))

end Short.Kneser
