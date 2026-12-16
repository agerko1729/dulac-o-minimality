module

public import Dulac.Dynamics.Transitions
public import Dulac.TimeChange.Clock

@[expose] public section

/-!
# Positive change of time on a compact orbit segment

The inverse clock adapts Alex Gerko's periodic construction in
[`Dulac/TimeChange/Clock.lean`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/TimeChange/Clock.lean)
by clamping the time at the ends of a compact interval.
-/

noncomputable section
open Set Filter Function Dulac.Surface

namespace DulacOmin

private theorem segment_clock {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < f t) :
    ∃ S : ℝ, ∃ g : ℝ → ℝ, 0 < S ∧ g 0 = 0 ∧ g S = T ∧
      MapsTo g (Icc 0 S) (Icc 0 T) ∧ ∀ t ∈ Icc 0 S, HasDerivAt g (f (g t))⁻¹ t := by
  let c := fun t : ℝ => max 0 (min t T)
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hci (t) : c t ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hce (t) (ht : t ∈ Icc 0 T) : c t = t := by simp [c, ht.1, ht.2]
  let v := f ∘ c
  have hv : Continuous v := hc.comp_continuous hcc hci
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT.le⟩ hc
  let a := f u
  have ha : 0 < a := hp u hu
  have hlow (t) : a ≤ v t := hm (hci t)
  let F := fun t : ℝ => ∫ s in 0..t, v s
  have h₀ : F 0 = 0 := intervalIntegral.integral_same
  have hd (t : ℝ) : HasDerivAt F (v t) t := (hv.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hinc : StrictMono F := strictMono_of_hasDerivAt_pos hd (fun t => ha.trans_le (hlow t))
  have hmono : Monotone (fun t => F t - a*t) := by
    apply monotone_of_hasDerivAt_nonneg (fun t => (hd t).sub ((hasDerivAt_id' t).const_mul a))
    intro t
    simpa using hlow t
  have hsur : Surjective F := by
    intro y
    let t := |y|/a
    have ht : 0 ≤ t := div_nonneg (abs_nonneg _) ha.le
    have he : a*t = |y| := mul_div_cancel₀ _ ha.ne'
    have h₁ := hmono (neg_nonpos.mpr ht)
    have h₂ := hmono ht
    simp only [h₀, mul_zero, sub_zero, mul_neg, he] at h₁ h₂
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc ((neg_nonpos.mpr ht).trans ht)
      (show ContinuousOn F _ from fun t _ => (hd t).continuousAt.continuousWithinAt)
      (show y ∈ Icc (F (-t)) (F t) from
        ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
    exact ⟨s, hs⟩
  let e := hinc.orderIsoOfSurjective F hsur
  have he (t : ℝ) : F (e.symm t) = t := e.apply_symm_apply t
  have hz : e.symm 0 = 0 := hinc.injective ((he 0).trans h₀.symm)
  have h₁ : e.symm (F T) = T := e.symm_apply_apply T
  have hs : MapsTo e.symm (Icc 0 (F T)) (Icc 0 T) := by
    intro t ht
    exact ⟨hz.symm.trans_le (e.symm.monotone ht.1), (e.symm.monotone ht.2).trans_eq h₁⟩
  refine ⟨F T, e.symm, h₀.symm.trans_lt (hinc hT), hz, h₁, hs, fun t ht => ?_⟩
  have hd' := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd (e.symm t))
    (ha.trans_le (hlow _)).ne' (Eventually.of_forall he)
  simpa [v, hce _ (hs ht)] using hd'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {U : Set E} {p q : E}

/-- A curve with any positive continuous speed gives an actual positive-time
orbit segment, including derivatives at the two endpoints. -/
theorem runs_of_speed {T : ℝ} (hT : 0 < T) {γ : ℝ → E} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < v t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (v t • X (γ t)) t)
    (hm : MapsTo γ (Icc 0 T) U) : Runs X U (γ 0) (γ T) := by
  obtain ⟨S, g, hS, h₀, h₁, hs, hder⟩ := segment_clock hT hv hp
  refine ⟨S, γ ∘ g, hS, congrArg γ h₀, congrArg γ h₁, fun t ht => ⟨?_, hm (hs ht)⟩⟩
  simpa only [comp_apply, smul_smul, inv_mul_cancel₀ (hp _ (hs ht)).ne', one_smul] using
    (hd _ (hs ht)).scomp t (hder t ht)

theorem runs_rescale {u : E → ℝ} (hu : ContinuousOn u U) (hp : ∀ x ∈ U, 0 < u x)
    (he : ∀ x ∈ U, X x = u x • Y x) : Runs X U p q ↔ Runs Y U p q := by
  have h {A B : E → E} {v : E → ℝ} (hc : ContinuousOn v U) (hv : ∀ x ∈ U, 0 < v x)
      (hab : ∀ x ∈ U, A x = v x • B x) (hr : Runs A U p q) : Runs B U p q := by
    obtain ⟨t, γ, ht, h₀, h₁, hd⟩ := hr
    have hm : MapsTo γ (Icc 0 t) U := fun s hs => (hd s hs).2
    rw [← h₀, ← h₁]
    exact runs_of_speed ht (hc.comp (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt) hm)
      (fun s hs => hv _ (hm hs)) (fun s hs => (hd s hs).1.congr_deriv (hab _ (hm hs))) hm
  refine ⟨h hu hp he, h (hu.inv₀ (fun x hx => (hp x hx).ne'))
    (fun x hx => inv_pos.mpr (hp x hx)) (fun x hx => ?_)⟩
  simp [he x hx, smul_smul, (hp x hx).ne']

end DulacOmin
