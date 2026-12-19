module

public import SharpLN.CountingDensity
public import SharpLN.CoordinateMinors

/-!
# Charts controlled by coordinate projections

Compactness bounds the coefficients in the row expansion of the
ambient differential. At each center an invertible minor dominates
the full Jacobian. Shrinking the chart preserves the comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set Filter Function FiberDescent Minors
open scoped Topology ContDiff

noncomputable section

variable {m q k D : ℕ} {b η : ℝ} {p : Piece m k}

def proj (p : Piece m k) (s : Fin k → Fin m) : p.source → E k :=
  projection s ∘ Subtype.val

structure Control (p : Piece m k) (C : ℝ) (c : Chart p.map) where
  index : Fin k → Fin m
  inject : InjOn (proj p index ∘ c.param) c.V
  diff : ∀ t ∈ c.V, DifferentiableAt ℝ (proj p index ∘ c.param) t
  bound : ∀ t ∈ c.V,
    |(fderiv ℝ (p.map ∘ c.param) t).det| ≤ C * |(fderiv ℝ (proj p index ∘ c.param) t).det|

variable (d : Presentation q b η D p)

theorem uniform_coeff :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ d.K, coeff (fderiv ℝ (d.L ∘ d.H) x) < C := by
  have hd : ContinuousOn (fun x => coeff (fderiv ℝ (d.L ∘ d.H) x)) d.K := by
    intro x hx
    have h := d.L.contDiff.contDiffAt.comp x (d.smooth x hx)
    exact (coeff_cont.continuousAt.comp (h.continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨C, hC⟩ := d.compact.bddAbove_image hd
  refine ⟨max C 0 + 1, by positivity, fun x hx => ?_⟩
  exact ((hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)).trans_lt (lt_add_one _)

private theorem inject_near {f : E k → E k} {T : E k →L[ℝ] E k}
    (hd : HasStrictFDerivAt f T 0) (ht : T.det ≠ 0) :
    ∃ U ∈ 𝓝 (0 : E k), InjOn f U := by
  have hker : T.toLinearMap.ker = ⊥ :=
    not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ht)
  let e := ContinuousLinearEquiv.ofBijective T hker
    (LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)))
  have he : HasStrictFDerivAt f (e : E k →L[ℝ] E k) 0 := hd
  let a := he.toOpenPartialHomeomorph f
  exact ⟨a.source, a.open_source.mem_nhds he.mem_toOpenPartialHomeomorph_source, a.injOn⟩

private theorem jac_cont {f : E k → E k} (h : ContDiffAt ℝ ∞ f 0) :
    ContinuousAt (fun t => |(fderiv ℝ f t).det|) 0 :=
  (ContinuousLinearMap.continuous_det.continuousAt.comp (h.continuousAt_fderiv (by simp))).abs

theorem controlled_chart (hlt : η < b) {C : ℝ}
    (hC : ∀ x ∈ d.K, coeff (fderiv ℝ (d.L ∘ d.H) x) < C) (x : p.source) :
    ∃ c : Chart p.map, x ∈ c.param '' c.V ∧ Nonempty (Control p C c) := by
  obtain ⟨c⟩ := d.charts x
  let w := fun t => (c.φ t).val
  let f := p.map ∘ c.φ
  let T := d.L.comp ((d.A x.val).comp (d.B x.val))
  have hx := d.included x.prop
  have hT : HasStrictFDerivAt (d.L ∘ d.H) T x.val :=
    d.L.hasStrictFDerivAt.comp x.val (d.derivative x.val hx)
  have hw : w 0 = x.val := congrArg Subtype.val c.center
  have hf : HasStrictFDerivAt f (T.comp c.tangent) 0 := by
    unfold f
    rw [d.map_eq]
    exact (hw.symm ▸ hT).comp 0 c.derivative
  have hd : (T.comp c.tangent).det ≠ 0 := by
    have hi := coframe_injective d.L (d.A x.val) ((d.B x.val).comp c.tangent)
      d.projection c.rank b η hlt c.angle (d.close_A x.val hx) (t := 1) ⟨zero_le_one, le_rfl⟩
    have hv : Injective (T.comp c.tangent) := by
      simpa [T, coframe, ContinuousLinearMap.comp_assoc] using hi
    exact fun he => LinearMap.det_eq_zero_iff_ker_ne_bot.mp he (LinearMap.ker_eq_bot.mpr hv)
  have hCT : coeff T < C := by rw [← hT.hasFDerivAt.fderiv]; exact hC x.val hx
  obtain ⟨s, hs⟩ := Minors.select _ _ hCT hd
  let r := proj p s ∘ c.φ
  have hr : HasStrictFDerivAt r ((projection s).comp c.tangent) 0 :=
    (projection s).hasStrictFDerivAt.comp 0 c.derivative
  have hd' : ((projection s).comp c.tangent).det ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hs
    exact hs.not_ge (abs_nonneg _)
  obtain ⟨U, hU, hi⟩ := inject_near hf hd
  obtain ⟨W, hW, hi'⟩ := inject_near hr hd'
  have sw (t : E k) (ht : t ∈ c.U) : ContDiffAt ℝ ∞ w t :=
    (c.smooth t ht).contDiffAt (c.openU.mem_nhds ht)
  have sf (t : E k) (ht : t ∈ c.U) : ContDiffAt ℝ ∞ f t := by
    unfold f
    rw [d.map_eq]
    exact d.L.contDiff.contDiffAt.comp t
      ((d.smooth _ (d.included (c.φ t).prop)).comp t (sw t ht))
  have sr (t : E k) (ht : t ∈ c.U) : ContDiffAt ℝ ∞ r t :=
    (projection s).contDiff.contDiffAt.comp t (sw t ht)
  have hn : ∀ᶠ t in 𝓝 0, |(fderiv ℝ f t).det| < C * |(fderiv ℝ r t).det| := by
    apply (jac_cont (sf 0 c.zero_mem)).eventually_lt
      (continuousAt_const.mul (jac_cont (sr 0 c.zero_mem)))
    change |(fderiv ℝ f 0).det| < C * |(fderiv ℝ r 0).det|
    rwa [hf.hasFDerivAt.fderiv, hr.hasFDerivAt.fderiv]
  obtain ⟨V, hsub, ho, hzero⟩ := mem_nhds_iff.mp
    (inter_mem (c.openU.mem_nhds c.zero_mem) (inter_mem hU (inter_mem hW hn)))
  have hV : V ⊆ c.U := hsub.trans inter_subset_left
  have hc := continuousOn_iff_continuous_domRestrict.mpr c.embedded.continuous
  have ho' : IsOpen (c.φ '' V) := by
    let e := fun t : c.U => c.φ t
    have hoe : IsOpenMap e := by
      apply c.embedded.isInducing.isOpenMap
      change IsOpen (range (c.U.domRestrict c.φ))
      rw [range_domRestrict]
      exact c.image_open
    have he : c.φ '' V = e '' (Subtype.val ⁻¹' V) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hV hu⟩, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, rfl⟩
    rw [he]
    exact hoe _ (ho.preimage continuous_subtype_val)
  let a : Chart p.map := ⟨V, c.φ, ho, ho', hc.mono hV, hi.mono (fun _ h => (hsub h).2.1),
    fun t h => (sf t (hV h)).differentiableAt (by simp)⟩
  refine ⟨a, ⟨0, hzero, c.center⟩, ⟨s, hi'.mono (fun _ h => (hsub h).2.2.1),
    fun t h => (sr t (hV h)).differentiableAt (by simp), fun t h => ?_⟩⟩
  exact le_of_lt (hsub h).2.2.2

/-- A common coefficient bound applies to all charts. Each chart
chooses its own projection from the same finite set. -/
theorem controlled_atlas (d : Presentation q b η D p) (hlt : η < b) (hne : p.source.Nonempty) :
    ∃ (a : Atlas p.map) (C : ℝ), 0 < C ∧ ∀ i, Nonempty (Control p C (a.chart i)) := by
  let : Nonempty p.source := hne.to_subtype
  obtain ⟨C, hpos, hC⟩ := uniform_coeff d
  choose c hc hd using controlled_chart d hlt hC
  obtain ⟨l, hl⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => (c x).param '' (c x).V) (fun x => (c x).open_image)
    (fun x _ => mem_iUnion_of_mem x (hc x))
  exact ⟨⟨fun i => c (l i), fun x => mem_iUnion.mp (hl (mem_univ x))⟩,
    C, hpos, fun i => hd (l i)⟩

end
end SharpLN.Sheets
