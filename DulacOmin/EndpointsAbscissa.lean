module

public import DulacOmin.EndpointsSplit

@[expose] public section

/-! # An increasing analytic change of abscissa -/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge

namespace DulacOmin.Transport

def changeX (f : ℝ → ℝ) (x : Plane) : Plane := (f x.1, x.2)

theorem analytic_changeX {f : ℝ → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x.1) :
    AnalyticAt ℝ (changeX f) x := (hf.comp analyticAt_fst).prod analyticAt_snd

theorem derivative_changeX {f : ℝ → ℝ} {x : Plane} (hf : AnalyticAt ℝ f x.1) (v : Plane) :
    fderiv ℝ (changeX f) x v = (deriv f x.1 * v.1, v.2) := by
  have h := ((hf.differentiableAt.hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_id (𝕜 := ℝ) x).fst).prodMk (hasFDerivAt_id (𝕜 := ℝ) x).snd).fderiv
  change fderiv ℝ (changeX f) x = _ at h
  rw [h]
  simp [mul_comm]

theorem left_inverse {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hd : 0 < deriv f 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, g (f x) = x := by
  let F := fun x : Plane => f x.2 - x.1
  have ha : AnalyticAt ℝ F (0,0) :=
    (hf.comp_of_eq (analyticAt_snd (p := ((0:ℝ), (0:ℝ)))) rfl).sub analyticAt_fst
  obtain ⟨g, hz, hg, _, he⟩ := analytic_event ha (by simpa [F] using hd.ne')
  have hp : Tendsto (fun x : ℝ => (f x, x)) (𝓝 0) (𝓝 (0,0)) := by
    simpa [h₀] using (hf.continuousAt.prodMk continuousAt_id).tendsto
  exact ⟨g, hg, hz, (hp.eventually he).mono fun x hx => hx.mp (by simp [F, h₀])⟩

/-- With a positive multiplier, an increasing change of abscissa preserves
definability on sufficiently narrow rectangles. The multiplier may vanish at
the origin. -/
theorem Side.change {T : Set Atom} {X Y : Plane → Plane} (hy : Side T Y)
    {f g v : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) (hd : 0 < deriv f 0)
    (hg : AnalyticAt ℝ g 0) (hl : ∀ᶠ x in 𝓝 0, g (f x) = x)
    (he : ∀ᶠ x in 𝓝 0, 0 < x → ContinuousAt v x ∧ 0 < v x ∧ ∀ z,
      fderiv ℝ (changeX f) (x,z) (X (x,z)) = v x • Y (f x,z)) : Side T X := by
  obtain ⟨e, he', H⟩ := hy
  obtain ⟨W, ho, hw, ha, hgraph⟩ := compact_analytic_graph (T := T) (isCompact_singleton (x := (0:ℝ)))
    (show AnalyticOnNhd ℝ g {0} from fun _ hx => by rw [mem_singleton_iff.mp hx]; exact hg)
  obtain ⟨c, hc, hw'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hw (mem_singleton _)))
  refine ⟨e, he', fun d hd' => ?_⟩
  obtain ⟨b, hb, J⟩ := H d hd'
  have hm := continuousAt_const.eventually_lt hf.deriv.continuousAt hd
  have hs := hf.continuousAt.eventually_lt continuousAt_const (h₀.trans_lt (lt_min hc hb))
  obtain ⟨u, hu, hh⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hl.and (he.and (hm.and hs))))
  refine ⟨u, hu, fun a ha' => ?_⟩
  have h (x : ℝ) (hx : x ∈ Icc 0 a) :=
    hh (mem_ball_zero_iff.mpr (show ‖x‖ < u from by simpa [abs_of_nonneg hx.1] using hx.2.trans_lt ha'.2))
  have hcf : ContinuousOn f (Icc 0 a) := fun _ hx => (h _ hx).1.continuousAt.continuousWithinAt
  have hinc : StrictMonoOn f (Icc 0 a) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hcf
    (fun _ hx => (h _ (interior_subset hx)).2.2.2.1)
  have hleft : (0:ℝ) ∈ Icc 0 a := left_mem_Icc.mpr ha'.1.le
  have hright : a ∈ Icc 0 a := right_mem_Icc.mpr ha'.1.le
  have hp : 0 < f a := h₀.symm.trans_lt (hinc hleft hright ha'.1)
  have hfc := (h a hright).2.2.2.2
  have hfw : Ioo 0 (f a) ⊆ W := fun x hx =>
    hw' (mem_ball_zero_iff.mpr (by simpa [abs_of_pos hx.1] using hx.2.trans (hfc.trans_le (min_le_left _ _))))
  let U := region a d
  let V := region (f a) d
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_lt continuous_abs continuous_const)
  let F := changeX f
  let G := changeX g
  have hF : MapsTo F U V := fun p hx =>
    ⟨⟨h₀.symm.trans_lt (hinc hleft (Ioo_subset_Icc_self hx.1) hx.1.1),
      hinc (Ioo_subset_Icc_self hx.1) hright hx.1.2⟩, hx.2⟩
  have hGF (p) (hx : p ∈ U) : G (F p) = p := Prod.ext (h _ (Ioo_subset_Icc_self hx.1)).2.1 rfl
  have hrev (p) (hx : p ∈ V) : G p ∈ U ∧ F (G p) = p := by
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ha'.1.le hcf
      (show p.1 ∈ Icc (f 0) (f a) from ⟨h₀.trans_le hx.1.1.le, hx.1.2.le⟩)
    have hs₀ : 0 < s := (hinc.lt_iff_lt hleft hs).mp (by rw [h₀, hs']; exact hx.1.1)
    have hs₁ : s < a := (hinc.lt_iff_lt hs hright).mp (by rw [hs']; exact hx.1.2)
    have hg' : g p.1 = s := hs' ▸ (h s hs).2.1
    have he' : G p = (s,p.2) := Prod.ext hg' rfl
    rw [he']
    exact ⟨⟨⟨hs₀, hs₁⟩, hx.2⟩, Prod.ext hs' rfl⟩
  have hgd (p) (hx : p ∈ V) : DifferentiableAt ℝ G p :=
    (analytic_changeX (ha _ (hfw hx.1))).differentiableAt
  have hfd (p) (hx : p ∈ U) : DifferentiableAt ℝ F p :=
    (analytic_changeX (h _ (Ioo_subset_Icc_self hx.1)).1).differentiableAt
  have hv' (p) (hx : p ∈ U) := (h _ (Ioo_subset_Icc_self hx.1)).2.2.1 hx.1.1
  let Z := fun p : Plane => v (G p).1 • Y p
  have hX (p) (hx : p ∈ U) : fderiv ℝ F p (X p) = Z (F p) := by
    dsimp only [Z]
    rw [hGF p hx]
    exact (hv' p hx).2.2 p.2
  have hY : Definable T (runSet Z V) := by
    have hcont : ContinuousOn (fun p : Plane => v (G p).1) V := fun p hx =>
      ((hv' _ (hrev p hx).1).1.comp_of_eq (hgd p hx).continuousAt.fst rfl).continuousWithinAt
    rw [rescale_set (X := Z) (Y := Y) hcont (fun p hx => (hv' _ (hrev p hx).1).2.1) (fun _ _ => rfl)]
    exact J _ ⟨hp, hfc.trans_le (min_le_right _ _)⟩
  have hdef : Definable T V := Chart.domain_def ((Chart.interval hp).prod (Chart.symmInterval hd'.1))
  have hG : DefMap T V G := (DefMap.prod hgraph DefMap.var).restrict hdef
    (fun _ hx => ⟨hfw hx.1, mem_univ _⟩)
  refine map_runSet hG hY hgd hfd (fun p hx => (hrev p hx).1) hF hGF ?_ hX
  intro p hx
  obtain ⟨hv, heq⟩ := hrev p hx
  have eqn : G ∘ F =ᶠ[𝓝 (G p)] id := (hU.eventually_mem hv).mono fun x hx => hGF x hx
  have he' := eqn.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hgd _ (hF hv)) (hfd _ hv), heq, fderiv_id] at he'
  have he'' := congrArg (fun L : Plane →L[ℝ] Plane => L (X (G p))) he'
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hX _ hv, heq] using he''

end DulacOmin.Transport
