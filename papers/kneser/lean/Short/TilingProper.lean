import Short.TilingLocal
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Sequences

/-! Compactness of convergent lifting problems in local seam coordinates. -/
noncomputable section
namespace Short.Kneser
open Set Filter Function Metric
open scoped Topology

def fiber (a : ℝ) (F : ℂ → ℂ) (y : ℂ) : Set (ℂ × ℤ) :=
  {p | p.1 ∈ tile a ∧ F p.1 + p.2 = y}

def foldPoint (a : ℝ) (k : ℤ) (w : ℂ) : ℂ × ℤ :=
  if w.re < a then (Complex.exp w, k-1) else (w,k)

variable {L : ℂ} {F : ℂ → ℂ} {y : ℂ} {p : ℂ × ℤ}

theorem InitialMap.fold_mem (H : InitialMap L F) (k : ℤ) {z : ℂ} (hz : z ∈ tile L.re) :
    ∀ᶠ w in 𝓝 z, foldPoint L.re k w ∈ fiber L.re F (F w + k) := by
  filter_upwards [H.near hz] with w hw
  rcases lt_or_ge w.re L.re with h|h
  · rw [foldPoint,ite_eq_left h]
    have h' := hw.2 h.le
    refine ⟨⟨h'.1.1,?_⟩,?_⟩
    · change ‖Complex.exp w‖ < _
      rwa [Complex.norm_exp,Real.exp_lt_exp]
    · change F (Complex.exp w) + ↑(k-1) = _
      rw [h'.2, Int.cast_sub,Int.cast_one]
      ring
  · rw [foldPoint,ite_eq_right h.not_gt]
    exact ⟨⟨h,hw.1⟩,rfl⟩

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
theorem InitialMap.extract (H : InitialMap L F)
    (hu : Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop)
    (hs : ∀ z ∈ initialRegion L, F (star z) = star (F z))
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
  have hl : z ≠ L := avoid_top hu hz' hm hi
  have hl' : z ≠ star L := by
    have hsc : Tendsto (fun n => star (u n)) atTop (𝓝 (star z)) :=
      (continuous_star.tendsto z).comp hz'
    have hsi : Tendsto (fun n => (F (star (u n))).im) atTop (𝓝 (-y.im)) := by
      refine hi.neg.congr' (Eventually.of_forall ?_)
      intro n
      change -(F (u n)).im = (F (star (u n))).im
      rw [hs _ (hm n)]
      rfl
    have hh := avoid_top hu hsc (fun n => star_mem_initialRegion (hm n)) hsi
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
