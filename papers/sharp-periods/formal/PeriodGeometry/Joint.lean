module

public import PeriodGeometry.PolyCauchy

@[expose] public section

/-!
# Joint analyticity of summable families

The full Cauchy kernel varies analytically in the Banach algebra
of continuous functions on a torus. Thus an interior sum is
jointly analytic as soon as the boundary traces are summable.
-/

noncomputable section

set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace SharpPeriods.PolyCauchy

variable {n : ℕ} (c : Point n) (R : ℝ)

def edge (i : Fin n) : Functions n :=
  ⟨fun u => rim c R u i, (continuous_apply i).comp (rim_continuous c R)⟩

def diff (i : Fin n) (x : Point n) : Functions n :=
  edge c R i - x i • 1

private theorem diff_apply (i : Fin n) (x : Point n) (u : Torus n) :
    diff c R i x u = rim c R u i - x i := by simp [diff,edge]

private theorem diff_unit {x : Point n} (hR : 0 ≤ R) (hx : x ∈ inside c R) (i : Fin n) :
    IsUnit (diff c R i x) := by
  apply (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr
  intro u h
  rw [diff_apply,sub_eq_zero] at h
  have hh := rim_norm c R hR u i
  rw [h] at hh
  exact (hx i).ne hh

def transform (x : Point n) : Functions n :=
  ∏ i, diff c R i c * Ring.inverse (diff c R i x)

theorem transform_analytic {x : Point n} (hR : 0 ≤ R) (hx : x ∈ inside c R) :
    AnalyticAt ℂ (transform c R) x := by
  apply Finset.analyticAt_fun_prod
  intro i _
  have hd : AnalyticAt ℂ (diff c R i) x :=
    analyticAt_const.sub (((ContinuousLinearMap.proj (R := ℂ) i).analyticAt x).smul analyticAt_const)
  obtain ⟨u,hu⟩ := diff_unit c R hR hx i
  have hi : AnalyticAt ℂ Ring.inverse (diff c R i x) := by rw [← hu]; exact analyticAt_inverse u
  exact analyticAt_const.mul (hi.comp hd)

private theorem inv_eval (F : Functions n) (h : IsUnit F) (u : Torus n) :
    Ring.inverse F u = (F u)⁻¹ := by
  obtain ⟨v,rfl⟩ := h
  rw [Ring.inverse_unit]
  apply eq_inv_of_mul_eq_one_left
  exact congrArg (fun g : Functions n => g u) (Units.inv_mul v)

theorem transform_apply {x : Point n} (hR : 0 ≤ R) (hx : x ∈ inside c R) (u : Torus n) :
    transform c R x u = ∏ i, kernel c R i x u := by
  unfold transform
  rw [ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [ContinuousMap.mul_apply, inv_eval _ (diff_unit c R hR hx i), diff_apply, diff_apply]
  rfl

variable {c R}

def trace (hR : 0 ≤ R) {f : Point n → ℂ} (hf : Separate c R f) : Functions n :=
  ⟨fun u => f (rim c R u), hf.1.comp_continuous (rim_continuous c R)
    (fun u j => (rim_norm c R hR u j).le)⟩

theorem formula : ∃ L : Functions n →L[ℂ] ℂ, ∀ (c : Point n) (R : ℝ) (hR : 0 ≤ R)
    (f : Point n → ℂ) (hf : Separate c R f) (x : Point n), x ∈ inside c R →
      L (transform c R x * trace hR hf) = f x := by
  obtain ⟨L,hL⟩ := operator (Finset.univ : Finset (Fin n))
  refine ⟨L,fun c R hR f hf x hx => hL c R hR f hf x hx _ fun u => ?_⟩
  have he : mix c R Finset.univ x u = rim c R u := by funext j; simp [mix]
  simp only [ContinuousMap.mul_apply, transform_apply c R hR hx,stage,he]
  rfl

theorem Separate.analytic {f : Point n → ℂ} (hf : Separate c R f) (hR : 0 ≤ R) :
    AnalyticOnNhd ℂ f (inside c R) := by
  obtain ⟨L,hL⟩ := formula (n := n)
  intro x hx
  have h : AnalyticAt ℂ (fun x => L (transform c R x * trace hR hf)) x :=
    (L.analyticAt _).comp ((transform_analytic c R hR hx).mul analyticAt_const)
  apply h.congr
  filter_upwards [(inside_open c R).mem_nhds hx] with y hy
  exact hL c R hR f hf y hy

/-- Joint analyticity of a normally converging series, using
only a summable norm bound on one closed polydisc. -/
theorem analytic_tsum {f : ℕ → Point n → ℂ} {b : ℕ → ℝ} (hR : 0 ≤ R)
    (hf : ∀ k, Separate c R (f k)) (hb : Summable b)
    (hn : ∀ k x, x ∈ box c R → ‖f k x‖ ≤ b k) :
    AnalyticOnNhd ℂ (fun x => ∑' k, f k x) (inside c R) := by
  let G := fun k => trace hR (hf k)
  have hg : Summable G := hb.of_norm_bounded fun k =>
    ((G k).norm_le_of_nonempty).mpr fun u => hn k _ fun j => (rim_norm c R hR u j).le
  obtain ⟨L,hL⟩ := formula (n := n)
  intro x hx
  have h : AnalyticAt ℂ (fun x => L (transform c R x * ∑' k, G k)) x :=
    (L.analyticAt _).comp ((transform_analytic c R hR hx).mul analyticAt_const)
  apply h.congr
  filter_upwards [(inside_open c R).mem_nhds hx] with y hy
  have hs := (hg.hasSum.mul_left (transform c R y)).map L L.continuous
  have he (k) : L (transform c R y * G k) = f k y := hL c R hR _ (hf k) y hy
  simpa only [Function.comp_def,he] using hs.tsum_eq.symm

end SharpPeriods.PolyCauchy