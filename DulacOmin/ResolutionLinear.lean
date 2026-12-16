module

public import DulacOmin.ResolutionCritical
public import DulacOmin.Singularity

@[expose] public section

/-!
# The linear part on an invariant divisor branch

Use a vertical branch. Analytic division triangularizes the velocities
with variable coefficients. If the two diagonal coefficients have the
same strict sign, a suitably weighted sum of squares has strictly signed
derivative in a punctured neighborhood. The first integral excludes this.
-/

noncomputable section
open Set Filter Topology Dulac
namespace DulacOmin.Resolution

variable {Y : Plane → Plane} {K : Set Plane} {F : Plane → ℝ}

private theorem triangular (h : AnalyticAt ℝ Y 0) (hz : Y 0 = 0)
    (ht : ∀ᶠ y in 𝓝 (0:ℝ), (Y (0,y)).1 = 0) :
    ∃ a b c : Plane → ℝ, AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧
      ∀ᶠ x in 𝓝 0, Y x = (x.1 * a x, x.1 * b x + x.2 * c x) := by
  obtain ⟨a,ha,_,he⟩ := Saddle.Axis.factor_x (analyticAt_fst.comp h) ht
  obtain ⟨b,hb,_,hf⟩ := Saddle.Axis.divide_x (analyticAt_snd.comp h)
  let g := fun x : Plane => (Y (0,x.2)).2
  have hg : AnalyticAt ℝ g 0 := (analyticAt_snd.comp h).comp_of_eq (analyticAt_const.prod analyticAt_snd) rfl
  obtain ⟨c,hc,_,hh⟩ := Saddle.Axis.factor_y hg (Filter.Eventually.of_forall (fun _ => congrArg Prod.snd hz))
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  filter_upwards [he,hf,hh] with x he hf hh
  exact Prod.ext he ((sub_eq_iff_eq_add.mp hf).trans (congrArg (x.1*b x + ·) hh))

private def energy (r : ℝ) (x : Plane) : ℝ := r*x.1*x.1 + x.2*x.2

private theorem differential (r : ℝ) (x y : Plane) :
    fderiv ℝ (energy r) x y = 2*(r*x.1*y.1 + x.2*y.2) := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have k := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hd := (((h.const_mul r).mul h).add (k.mul k)).fderiv
  change fderiv ℝ (energy r) _ = _ at hd
  rw [hd]
  simp
  ring

private theorem definite {a b c r x y : ℝ} (h : b^2 < 4*r*a*c)
    (he : 2*(r*x*(x*a) + y*(x*b+y*c)) = 0) : x = 0 ∧ y = 0 := by
  have hc : c ≠ 0 := by rintro rfl; simp only [mul_zero] at h; exact (sq_nonneg b).not_gt h
  have hh : (4*r*a*c - b^2)*x^2 + (b*x+2*c*y)^2 = 0 := by linear_combination 2*c*he
  have hx : x = 0 := by
    by_contra hn
    have hpos := mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hn)
    exact (add_pos_of_pos_of_nonneg hpos (sq_nonneg _)).ne' hh
  subst x
  simpa [hc] using he

theorem Varying.spectrum (h : Varying Y K F) (h₀ : 0 ∈ K) (hz : Y 0 = 0)
    (ht : ∀ᶠ y in 𝓝 (0:ℝ), (Y (0,y)).1 = 0) :
    ∃ a b c : ℝ, a*c ≤ 0 ∧ ∀ x, fderiv ℝ Y 0 x = (x.1*a,x.1*b+x.2*c) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := triangular (h.analytic _ h₀) hz ht
  refine ⟨a 0,b 0,c 0,?_,?_⟩
  · by_contra! hn
    obtain ⟨r,hr⟩ := exists_gt (max 0 (b 0 ^ 2 / (4 * (a 0 * c 0))))
    have hpos := (le_max_left _ _).trans_lt hr
    have hdisc : b 0 ^ 2 < 4*r*a 0*c 0 := by
      have hlt := (div_lt_iff₀ (show 0 < 4 * (a 0 * c 0) by positivity)).mp
        ((le_max_right _ _).trans_lt hr)
      linarith
    have hnear : ∀ᶠ x in 𝓝 (0:Plane), b x ^ 2 < 4*r*a x*c x :=
      (hb.continuousAt.pow 2).eventually_lt
        ((continuousAt_const.mul ha.continuousAt).mul hc.continuousAt) hdisc
    have hm (x : Plane) (hx : x ≠ 0) : energy r 0 < energy r x := by
      have hv : 0 < r*x.1^2 + x.2^2 := by
        by_cases he : x.1 = 0
        · have hne : x.2 ≠ 0 := fun h => hx (Prod.ext he h)
          positivity
        positivity
      simpa [energy,pow_two,mul_assoc] using hv
    obtain ⟨x,⟨he,hh⟩,hx,hg⟩ := h.stationary h₀ (g := energy r) (by unfold energy; fun_prop)
      hm (he.and hnear)
    rw [differential,he] at hg
    obtain ⟨h₁,h₂⟩ := definite hh hg
    exact hx (Prod.ext h₁ h₂)
  intro x
  have hp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0:Plane))
  have hq := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0:Plane))
  have hd := (hp.mul ha.differentiableAt.hasFDerivAt).prodMk
    ((hp.mul hb.differentiableAt.hasFDerivAt).add (hq.mul hc.differentiableAt.hasFDerivAt))
  rw [(hd.congr_of_eventuallyEq he).fderiv]
  simp [mul_comm]

/-- A non-nilpotent linear part at an isolated singularity has
saddle or saddle-node spectrum when an invariant branch is present. -/
theorem Varying.classify (h : Varying Y K F) (h₀ : 0 ∈ K) (hz : Y 0 = 0)
    (ht : ∀ᶠ y in 𝓝 (0:ℝ), (Y (0,y)).1 = 0)
    (hi : ∀ᶠ x in 𝓝 0, Y x = 0 → x = 0)
    (hn : ∃ v, fderiv ℝ Y 0 (fderiv ℝ Y 0 v) ≠ 0) : SaddleOrNode Y 0 := by
  obtain ⟨a,b,c,hs,hd⟩ := h.spectrum h₀ hz ht
  have he : a ≠ c := by
    rintro rfl
    have hz : a = 0 := by nlinarith
    obtain ⟨v,hv⟩ := hn
    exact hv (by simp [hd,hz])
  let v : Plane := (a-c,b)
  let w : Plane := (0,1)
  have hv : v ≠ 0 := fun h => sub_ne_zero.mpr he (congrArg Prod.fst h)
  have hw : w ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have he₁ : fderiv ℝ Y 0 v = a • v := by rw [hd]; ext <;> simp [v] <;> ring
  have he₂ : fderiv ℝ Y 0 w = c • w := by rw [hd]; ext <;> simp [w]
  refine ⟨h.analytic _ h₀,hz,?_⟩
  rcases hs.eq_or_lt with hh | hh
  · rcases mul_eq_zero.mp hh with hz | hz
    · exact ⟨a,c,v,w,hv,hw,he₁,he₂,.inr ⟨hz,fun h => he (hz.trans h.symm),hi⟩⟩
    exact ⟨c,a,w,v,hw,hv,he₂,he₁,.inr ⟨hz,fun h => he (h.trans hz.symm),hi⟩⟩
  rcases mul_neg_iff.mp hh with hh | hh
  · exact ⟨a,c,v,w,hv,hw,he₁,he₂,.inl hh⟩
  exact ⟨c,a,w,v,hw,hv,he₂,he₁,.inl ⟨hh.2,hh.1⟩⟩

end DulacOmin.Resolution
