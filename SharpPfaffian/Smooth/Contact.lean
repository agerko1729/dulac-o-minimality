module

public import SharpPfaffian.Extension.Topology
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Where a continuous function admits quadratic supports

Maximizing a function minus a sufficiently steep quadratic on a
closed ball gives a point of upper contact in its interior. The
same argument applies to the negative. When both contacts exist,
their linear terms agree and squeeze the Fréchet derivative. This
argument will give generic differentiability from the frontier bound
for *two* definable sets.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter Metric

open scoped Topology

namespace Contact

variable {n : ℕ} {U : Set (RealSpace n)} {f : RealSpace n → ℝ}

/-- Squared Euclidean radius. The ambient topology uses the sup norm. -/
def radius (a x : RealSpace n) : ℝ := ∑ i, (x i - a i)^2

@[simp] theorem radius_self (a : RealSpace n) : radius a a = 0 := by simp [radius]

theorem radius_continuous (a : RealSpace n) : Continuous (radius a) := by
  unfold radius
  fun_prop

theorem radius_bound (a x : RealSpace n) : (dist x a)^2 ≤ radius a x := by
  have h : 0 ≤ radius a x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : ‖x - a‖ ≤ Real.sqrt (radius a x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have hi : (x i - a i)^2 ≤ radius a x :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - a j)) (Finset.mem_univ i)
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (radius a x), sq_abs (x i - a i)]
  rw [dist_eq_norm]
  nlinarith [Real.sq_sqrt h, norm_nonneg (x - a)]

/-- Express a neighborhood by a polynomial inequality. -/
theorem eventually_radius {x : RealSpace n} {P : RealSpace n → Prop} :
    (∀ᶠ y in 𝓝 x, P y) ↔ ∃ r : ℝ, 0 < r ∧ ∀ y, radius x y < r → P y := by
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨r^2, by positivity, fun y hy => hs ?_⟩
    change dist y x < r
    nlinarith [radius_bound x y]
  · rintro ⟨r, hr, hs⟩
    exact ((radius_continuous x).continuousAt.eventually_lt continuousAt_const
      (by simpa using hr)).mono hs

/-- An upper quadratic support, with center and scale left free. -/
def Touch (f : RealSpace n → ℝ) (x a : RealSpace n) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, f y - f x ≤ c * (radius a y - radius a x)

def contact (U : Set (RealSpace n)) (f : RealSpace n → ℝ) :=
  {x ∈ U | ∃ a c, Touch f x a c}

theorem exists_touch (ho : IsOpen U) (hu : U.Nonempty) (hf : ContinuousOn f U) :
    (contact U f).Nonempty := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp ho a ha
  let r := R/2
  have hr : 0 < r := half_pos hR
  let K := closedBall a r
  have hk : K ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans hsub
  have hka : a ∈ K := mem_closedBall_self hr.le
  have hc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨b, hb, hm⟩ := hc.exists_isMaxOn ⟨a, hka⟩ (hf.mono hk)
  let c := (f b - f a + 1) / r^2
  have hm' : f a ≤ f b := hm hka
  have hp : 0 < c := div_pos (by linarith) (by positivity)
  have hq : c * r^2 = f b - f a + 1 := div_mul_cancel₀ _ (by positivity)
  let g := fun y => f y - c * radius a y
  have hg : ContinuousOn g K :=
    (hf.mono hk).sub (continuous_const.mul (radius_continuous a)).continuousOn
  obtain ⟨x, hx, hx'⟩ := hc.exists_isMaxOn ⟨a, hka⟩ hg
  have hx'' : x ∈ ball a r := by
    change dist x a < r
    by_contra! hn
    have he : r^2 ≤ radius a x := (pow_le_pow_left₀ hr.le hn _).trans (radius_bound a x)
    have hl : f a ≤ f x - c * radius a x := by simpa [g] using hx' hka
    have hu' : f x ≤ f b := hm hx
    linarith [mul_le_mul_of_nonneg_left he hp.le]
  refine ⟨x, hk hx, a, c, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx''] with y hy
  have he : g y ≤ g x := hx' (ball_subset_closedBall hy)
  dsimp [g] at he
  linarith

theorem dense_contact (ho : IsOpen U) (hf : ContinuousOn f U) :
    U ⊆ closure (contact U f) := by
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro V hv hV
  obtain ⟨y, ⟨hy, hu⟩, hh⟩ := exists_touch (hv.inter ho) ⟨x, hV, hx⟩ (hf.mono inter_subset_right)
  exact ⟨y, hy, hu, hh⟩

/-- Matching supports above and below force Fréchet differentiability. -/
theorem squeeze {g h : RealSpace n → ℝ} {x : RealSpace n}
    {p q : RealSpace n →L[ℝ] ℝ} (hg : HasFDerivAt g p x) (hh : HasFDerivAt h q x)
    (hl : ∀ᶠ y in 𝓝 x, g y - g x ≤ f y - f x)
    (hr : ∀ᶠ y in 𝓝 x, f y - f x ≤ h y - h x) : HasFDerivAt f q x := by
  have hm : IsLocalMin (fun y => h y - g y) x := by
    filter_upwards [hl, hr] with y hy hy'
    linarith
  have he : q = p := sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hh.sub hg))
  subst p
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hg hh ⊢
  intro c hc
  filter_upwards [hg hc, hh hc, hl, hr] with y h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs, abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

def gradient (x a : RealSpace n) (c : ℝ) : RealSpace n := fun i => 2*c*(x i - a i)

def dot (p : RealSpace n) : RealSpace n →L[ℝ] ℝ :=
  ∑ i, p i • ContinuousLinearMap.proj i

theorem dot_apply (p z : RealSpace n) : dot p z = ∑ i, p i * z i := by
  simp [dot, smul_eq_mul]

theorem dot_injective : Function.Injective (dot (n := n)) := by
  intro p q h
  funext i
  have he := DFunLike.congr_fun h (fun j => if i = j then 1 else 0)
  simpa [dot_apply, mul_ite] using he

theorem dot_continuous : Continuous (dot (n := n)) := by
  unfold dot
  fun_prop

theorem hasFDerivAt_radius (x a : RealSpace n) (c : ℝ) :
    HasFDerivAt (fun y => c * radius a y) (dot (gradient x a c)) x := by
  have hi (i : Fin n) :=
    ((((ContinuousLinearMap.proj i : RealSpace n →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const
      (a i)).pow 2).const_mul c
  simpa [radius, dot, gradient, Finset.mul_sum, smul_smul, mul_left_comm, mul_assoc]
    using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hi i)

theorem Touch.derivative {x a : RealSpace n} {c : ℝ}
    (h : Touch f x a c) (hl : ∃ b d, Touch (-f) x b d) :
    HasFDerivAt f (dot (gradient x a c)) x := by
  obtain ⟨b, d, hd⟩ := hl
  refine squeeze (hasFDerivAt_radius x b (-d)) (hasFDerivAt_radius x a c) ?_ ?_
  · filter_upwards [hd] with y hy
    change -f y - -f x ≤ _ at hy
    linarith
  · filter_upwards [h] with y hy
    linarith

end Contact

end SharpLN.Extension
