module

public import DulacOmin.EndpointsShorten
public import DulacOmin.Cone

@[expose] public section

/-!
# A saddle coalescing with a node

This is the introductory polynomial example of *A common o-minimal
structure for Dulac maps and first returns*. We compute a genuine
first hit of the vertical line for both signs of the parameter and
at parameter zero. An ordered-ring formula using the shortened
transition graph at zero recovers the unrestricted exponential.
-/

noncomputable section
open Set Function Dulac Dulac.Surface
namespace DulacOmin.Unfolding

def field (μ : ℝ) (p : Plane) : Plane := (p.1 * (p.1 + μ), -p.2)

def height (μ b c s : ℝ) : ℝ :=
  if μ = 0 then b * Real.exp (1 / c - 1 / s)
  else b * (s * (c + μ) / (c * (s + μ))) ^ (1 / μ)

def outlet (c : ℝ) : Set Plane := {p | p.1 = c}

private def clock (μ x : ℝ) : ℝ :=
  if μ = 0 then -x⁻¹ else (Real.log x - Real.log (x + μ)) / μ

private def speed (μ x : ℝ) : ℝ := (x * (x + μ))⁻¹

private def right (μ : ℝ) : Set Plane := {p | max 0 (-μ) < p.1}

variable {μ b c s x : ℝ}

private theorem right_pos (h : max 0 (-μ) < x) : 0 < x ∧ 0 < x + μ := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact ⟨h₁, by linarith⟩

theorem analytic (μ : ℝ) : AnalyticOnNhd ℝ (field μ) univ :=
  fun _ _ => (analyticAt_fst.mul (analyticAt_fst.add analyticAt_const)).prod analyticAt_snd.neg

private theorem clock_deriv (hx : max 0 (-μ) < x) : HasDerivAt (clock μ) (speed μ x) x := by
  obtain ⟨hp, hy⟩ := right_pos hx
  by_cases hμ : μ = 0
  · subst μ
    unfold clock speed
    simp only [ite_true, add_zero]
    exact ((hasDerivAt_id' x).inv hp.ne').neg.congr_deriv (by ring)
  unfold clock speed
  simp only [ite_eq_right hμ]
  refine (((Real.hasDerivAt_log hp.ne').sub
    (((hasDerivAt_id' x).add_const μ).log hy.ne')).div_const μ).congr_deriv ?_
  field_simp
  ring

private theorem height_eq (hs : max 0 (-μ) < s) (hc : max 0 (-μ) < c) :
    height μ b c s = b * Real.exp (clock μ s - clock μ c) := by
  by_cases hμ : μ = 0
  · simp only [height, clock, ite_eq_left hμ, one_div]
    congr 2
    ring
  obtain ⟨hs, hs'⟩ := right_pos hs
  obtain ⟨hc, hc'⟩ := right_pos hc
  have hp : 0 < s * (c + μ) / (c * (s + μ)) := div_pos (mul_pos hs hc') (mul_pos hc hs')
  simp only [height, clock, ite_eq_right hμ]
  rw [Real.rpow_def_of_pos hp, Real.log_div (mul_pos hs hc').ne' (mul_pos hc hs').ne',
    Real.log_mul hs.ne' hc'.ne', Real.log_mul hc.ne' hs'.ne']
  congr 2
  ring

private theorem run (hs : max 0 (-μ) < s) (hsc : s < c) :
    Runs (field μ) (right μ) (s, b) (c, height μ b c s) := by
  let f := fun x => (x, b * Real.exp (clock μ s - clock μ x))
  have hd (x) (hx : max 0 (-μ) < x) : HasDerivAt f (speed μ x • field μ (f x)) x := by
    obtain ⟨hx₀, hx₁⟩ := right_pos hx
    have h := ((clock_deriv hx).const_sub (clock μ s)).exp.const_mul b
    refine ((hasDerivAt_id' x).prodMk h).congr_deriv ?_
    apply Prod.ext
    · exact (inv_mul_cancel₀ (mul_pos hx₀ hx₁).ne').symm
    change b * (Real.exp (clock μ s - clock μ x) * -speed μ x) =
      speed μ x * -(b * Real.exp (clock μ s - clock μ x))
    ring
  have hsp (t : ℝ) (ht : t ∈ Icc 0 (c - s)) : 0 < (t + s) * (t + s + μ) := by
    obtain ⟨h₁, h₂⟩ := right_pos (hs.trans_le (le_add_of_nonneg_left ht.1))
    exact mul_pos h₁ h₂
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (c - s)) : max 0 (-μ) < t + s :=
    hs.trans_le (le_add_of_nonneg_left ht.1)
  have h : Runs (field μ) (right μ) (f (0 + s)) (f (c - s + s)) := by
    refine runs_of_speed (γ := fun t => f (t + s)) (v := fun t => speed μ (t + s))
      (sub_pos.mpr hsc) ?_ (fun t ht => inv_pos.mpr (hsp t ht))
      (fun t ht => (hd _ (hmem t ht)).comp_add_const t s) hmem
    exact ((continuous_id.add continuous_const).mul
      ((continuous_id.add continuous_const).add continuous_const)).continuousOn.inv₀
      (fun t ht => (hsp t ht).ne')
  rw [height_eq hs (hs.trans hsc)]
  simpa only [zero_add, sub_add_cancel, f, sub_self, Real.exp_zero, mul_one] using h

/-- The inlet range suffices for either sign of the parameter. It
also forces both $c$ and $c+\mu$ to be positive. -/
theorem first (hs : max 0 (-μ) < s) (hsc : s < c) (y : ℝ) :
    Cone.FirstHit (field μ) (Cone.regular (field μ) univ) (outlet c) (s, b) (c, y) ↔
      y = height μ b c s := by
  have hm : Cone.FirstHit (field μ) (Cone.regular (field μ) univ) (outlet c)
      (s, b) (c, height μ b c s) := by
    obtain ⟨T, u, hT, h₀, h₁, hu⟩ := run (b := b) hs hsc
    have hv (t) (ht : t ∈ Icc 0 T) : 0 < (field μ (u t)).1 :=
      mul_pos (right_pos (hu t ht).2).1 (right_pos (hu t ht).2).2
    have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt (fun t => (u t).1) (field μ (u t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht).1
    have hi : StrictMonoOn (fun t => (u t).1) (Icc 0 T) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).deriv.symm ▸ hv t (interior_subset ht))
    refine ⟨rfl, T, u, hT, h₀, h₁, fun t ht => ⟨(hu t ht).1, mem_univ _, ?_⟩, ?_⟩
    · exact fun he => (hv t ht).ne' (congrArg Prod.fst he)
    intro t ht he
    have hh := hi (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hT.le) ht.2
    exact hh.ne (he.trans (congrArg Prod.fst h₁).symm)
  constructor
  · intro h
    exact congrArg Prod.snd (Transport.firstHit_unique ((analytic μ).mono (subset_univ _)) h hm)
  rintro rfl
  exact hm

/-- A trajectory reaching the vertical line in positive time must
have started strictly between the rightmost stationary abscissa
and that line. -/
theorem first_domain (hμ : |μ| < c) (s y : ℝ) :
    Cone.FirstHit (field μ) (Cone.regular (field μ) univ) (outlet c) (s, b) (c, y) ↔
      max 0 (-μ) < s ∧ s < c ∧ y = height μ b c s := by
  refine ⟨fun hh => ?_, fun h => (first h.1 h.2.1 _).mpr h.2.2⟩
  obtain ⟨T, u, hT, h₀, h₁, hu, _⟩ := hh.2
  let e := max 0 (-μ)
  have he : e < c := max_lt ((abs_nonneg μ).trans_lt hμ) ((neg_le_abs μ).trans_lt hμ)
  let f := fun z => (z + e) * (z + e + μ)
  let X := fun t => (u t).1 - e
  have hf (z) : AnalyticAt ℝ f z :=
    (analyticAt_id.add analyticAt_const).mul ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  have hf₀ : f 0 = 0 := by
    rcases le_total 0 (-μ) with h | h
    · simp [f, e, max_eq_right h]
    · simp [f, e, max_eq_left h]
  have hd (t) (ht : t ∈ Icc 0 T) : HasDerivAt X (f (X t)) t := by
    have hu' := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hu t ht).1
    exact (hu'.sub_const e).congr_deriv (by simp [f, X, field])
  have hc : ContinuousOn X (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hend : 0 < X T := by simpa [X, h₁] using he
  have hpos (t) (ht : t ∈ Icc 0 T) : 0 < X t := by
    by_contra! h
    obtain ⟨r, hr, hz⟩ := intermediate_value_Icc ht.2 (hc.mono (Icc_subset_Icc_left ht.1))
      (show 0 ∈ Icc (X t) (X T) from ⟨h, hend.le⟩)
    exact hend.ne' (Transport.zeros hf hf₀ (Icc_subset_Icc_left ht.1 hr) hz hd T (right_mem_Icc.mpr hT.le))
  have hm : StrictMonoOn X (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) hc
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    have hp := right_pos (lt_add_of_pos_left e (hpos t (interior_subset ht)))
    exact mul_pos hp.1 hp.2
  have hs : max 0 (-μ) < s := by simpa [X, e, h₀] using hpos 0 (left_mem_Icc.mpr hT.le)
  have hsc : s < c := by
    simpa [X, h₀, h₁] using hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  exact ⟨hs, hsc, (first hs hsc y).mp hh⟩

private theorem height_eq_mul_exp {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : x * s * t = s - t) : height 0 b c s = Real.exp x * height 0 b c t := by
  have he : x = 1 / t - 1 / s := by
    field_simp
    rw [mul_right_comm]
    exact h
  simp only [height, ite_true]
  rw [mul_left_comm (Real.exp x) b, ← Real.exp_add, he]
  congr 2
  ring

/-- The witnesses and equations on the right use only the positive
interval, field operations and the graph of the function at zero
parameter. This formula works on every shortened representative. -/
theorem exponential {d : ℝ} (hb : 0 < b) (hd : 0 < d) (hdc : d ≤ c) (x z : ℝ) :
    z = Real.exp x ↔ ∃ s ∈ Ioo 0 d, ∃ t ∈ Ioo 0 d, ∃ y w : ℝ,
      Cone.FirstHit (field 0) (Cone.regular (field 0) univ) (outlet c) (s, b) (c, y) ∧
      Cone.FirstHit (field 0) (Cone.regular (field 0) univ) (outlet c) (t, b) (c, w) ∧
      x * s * t = s - t ∧ y = z * w := by
  have hf (s) (hs : s ∈ Ioo 0 d) (y) :
      Cone.FirstHit (field 0) (Cone.regular (field 0) univ) (outlet c) (s, b) (c, y) ↔
        y = height 0 b c s := first (by simpa using hs.1) (hs.2.trans_le hdc) y
  constructor
  · rintro rfl
    obtain ⟨u, hu⟩ := exists_gt (max d⁻¹ (d⁻¹ - x))
    have h₁ := (max_lt_iff.mp hu).1
    have h₂ : d⁻¹ < u + x := by linarith [(max_lt_iff.mp hu).2]
    have hpos := inv_pos.mpr hd
    have hsmall (v : ℝ) (hv : d⁻¹ < v) : v⁻¹ ∈ Ioo 0 d :=
      ⟨inv_pos.mpr (hpos.trans hv), by simpa using (inv_lt_inv₀ (hpos.trans hv) hpos).mpr hv⟩
    have he : x * u⁻¹ * (u + x)⁻¹ = u⁻¹ - (u + x)⁻¹ := by
      field_simp [(hpos.trans h₁).ne', (hpos.trans h₂).ne']
      ring
    exact ⟨_, hsmall _ h₁, _, hsmall _ h₂, _, _, (hf _ (hsmall _ h₁) _).mpr rfl,
      (hf _ (hsmall _ h₂) _).mpr rfl, he, height_eq_mul_exp (hsmall _ h₁).1 (hsmall _ h₂).1 he⟩
  rintro ⟨s, hs, t, ht, y, w, hy, hw, he, hzw⟩
  have hn : height 0 b c t ≠ 0 := by simpa [height] using hb.ne'
  rw [(hf _ hs _).mp hy, (hf _ ht _).mp hw, height_eq_mul_exp hs.1 ht.1 he] at hzw
  exact mul_right_cancel₀ hn hzw.symm

end DulacOmin.Unfolding
