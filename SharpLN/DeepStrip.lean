module

public import SharpLN.DeepOscillation
public import SharpLN.AffineWalls
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform slope on long logarithmic strips

A ray denotes the logarithmic cover of a punctured disc.
The complex variable on this cover has real part equal to
depth below the outer circle. All estimates are independent
of the total length and hold uniformly on connected families.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.DeepLog

noncomputable section

open Complex Metric Set Walls

def depth (e : Edge) (t : ℝ) : ℝ :=
  match e with
  | .ray => t
  | .segment L _ => min t (L - t)

def strip (e : Edge) : Set ℂ := {z | 0 < depth e z.re}

def core (e : Edge) (D : ℝ) : Set ℂ := {z | D ≤ depth e z.re}

theorem depth_le (e : Edge) (t : ℝ) : depth e t ≤ t := by
  cases e with | ray => exact le_rfl | segment => exact min_le_left _ _

theorem core_convex (e : Edge) (D : ℝ) : Convex ℝ (core e D) := by
  cases e with
  | ray => exact (convex_Ici D).linear_preimage reCLM.toLinearMap
  | segment L h =>
    have he : core (.segment L h) D = reCLM ⁻¹' Icc D (L - D) := by
      ext x
      simp only [core, depth, mem_ofPred_eq, le_min_iff, mem_preimage, mem_Icc, reCLM_apply]
      exact and_congr_right fun _ => le_sub_comm
    rw [he]
    exact (convex_Icc _ _).linear_preimage reCLM.toLinearMap

theorem core_inside (e : Edge) {D : ℝ} (hd : 0 < D) : core e D ⊆ strip e :=
  fun _ hz => hd.trans_le hz

theorem strip_disc (e : Edge) (z : ℂ) : ball z (depth e z.re) ⊆ strip e := by
  intro x hx
  have h : ‖x - z‖ < depth e z.re := by simpa [dist_eq_norm] using mem_ball.mp hx
  have hs := abs_lt.mp ((abs_re_le_norm (x - z)).trans_lt h)
  rw [sub_re] at hs
  have hl := depth_le e z.re
  have hx' : 0 < x.re := by linarith
  cases e with
  | ray => exact hx'
  | segment L hp =>
    change 0 < min _ _
    exact lt_min hx' (by have := min_le_right z.re (L - z.re); unfold depth at hs; linarith)

variable {α : Type*} [TopologicalSpace α] {V : Set α} {e : Edge} {M D : ℝ}

/-- Family of nonzero holomorphic functions in the strip,
periodic along the imaginary axis. -/
structure Family (V : Set α) (e : Edge) (M : ℝ) where
  P : α → ℂ → ℂ
  diff : ∀ a ∈ V, ∀ z ∈ strip e, DifferentiableAt ℂ (P a) z
  nonzero : ∀ a ∈ V, ∀ z ∈ strip e, P a z ≠ 0
  periodic : ∀ a ∈ V, Function.Periodic (P a) period
  bound : ∀ a ∈ V, ∀ z ∈ strip e, ‖logRate (P a) z‖ ≤ M
  continuous : ContinuousOn (fun x : α × ℂ => logRate (P x.1) x.2) (V ×ˢ strip e)

variable (F : Family V e M)

def Family.Exponent (D : ℝ) (m : ℤ) : Prop :=
  |(m : ℝ)| ≤ M ∧ ∀ a ∈ V, ∀ z ∈ core e D,
    ‖logRate (F.P a) z - m‖ ≤ 512 * M / (depth e z.re) ^ 2

theorem Family.exponent (hc : IsConnected V) (hd : 64 < D) (hM : 0 ≤ M)
    (hsmall : 512 * M / D ^ 2 < 1 / 2) : ∃ m, F.Exponent D m := by
  by_cases h : (core e D).Nonempty
  swap
  · exact ⟨0, by simpa using hM, fun _ _ z hz => (h ⟨z, hz⟩).elim⟩
  have ht := hc.prod ((core_convex e D).isConnected h)
  have hd' : 0 < D := by linarith
  have hs : V ×ˢ core e D ⊆ V ×ˢ strip e := fun _ hx => ⟨hx.1, core_inside e hd' hx.2⟩
  let E := fun x : α × ℂ => 512 * M / (depth e x.2.re) ^ 2
  have hv (x : α × ℂ) (hx : x ∈ V ×ˢ core e D) : E x < 1 / 2 := by
    apply lt_of_le_of_lt _ hsmall
    unfold E
    have hR : D ≤ depth e x.2.re := hx.2
    gcongr
  have hb (x : α × ℂ) (hx : x ∈ V ×ˢ core e D) :
      ∃ m : ℤ, |(m : ℝ)| ≤ M ∧ ‖logRate (F.P x.1) x.2 - m‖ ≤ E x :=
    slope (hd.trans_le hx.2)
      (fun y hy => (F.diff _ hx.1 y (strip_disc _ _ hy)).differentiableWithinAt)
      (fun y hy => F.nonzero _ hx.1 y (strip_disc _ _ hy)) (F.periodic _ hx.1)
      (fun y hy => F.bound _ hx.1 y (strip_disc _ _ hy))
  obtain ⟨m, hm, hu⟩ := common_slope ht (F.continuous.mono hs) hv hb
  exact ⟨m, hm, fun a ha z hz => hu (a, z) ⟨ha, hz⟩⟩

def center (e : Edge) (D : ℝ) : ℝ :=
  match e with
  | .ray => D
  | .segment L _ => L / 2

namespace Family

variable {F} {m : ℤ} (H : F.Exponent D m) {u : α} (hu : u ∈ V) (hd : 0 < D)

include H hu hd in
private theorem Exponent.half {a b : ℝ} (ha : D ≤ a) (hab : a ≤ b) {x v : ℂ} (hv : ‖v‖ = 1)
    (he : ∀ t ∈ Icc a b, depth e (line x v t).re = t) :
    |defect (F.P u) m (line x v b) - defect (F.P u) m (line x v a)| ≤ 512 * M / D := by
  have hm := (abs_nonneg _).trans H.1
  have hp (t) (ht : t ∈ Icc a b) : line x v t ∈ core e D := by
    change D ≤ depth _ _
    rw [he t ht]
    exact ha.trans ht.1
  have h := radial m (hd.trans_le ha) hab hv
    (fun t ht => F.diff _ hu _ (core_inside e hd (hp _ ht)))
    (fun t ht => F.nonzero _ hu _ (core_inside e hd (hp _ ht)))
    (B := 512 * M) (fun t ht => by
      simpa only [he t ht] using H.2 u hu _ (hp _ ht))
  refine h.trans ((sub_le_self _ ?_).trans ?_)
  · have hb : 0 < b := (hd.trans_le ha).trans_le hab
    positivity
  · gcongr

include H hu hd in
theorem Exponent.radial {t : ℝ} (ht : D ≤ depth e t) :
    |defect (F.P u) m t - defect (F.P u) m (center e D)| ≤ 512 * M / D := by
  cases e with
  | ray =>
    have h := H.half hu hd (a := D) (b := t) le_rfl ht (x := 0) (v := 1) norm_one
      (by simp [line, depth])
    simpa [line, center] using h
  | segment L hL =>
    have hl := le_min_iff.mp ht
    rw [abs_sub_comm]
    by_cases h : t ≤ L / 2
    · have h' := H.half hu hd hl.1 h (x := 0) (v := 1) norm_one (by
        intro s hs
        simp only [line, one_mul, zero_add, ofReal_re, depth]
        exact min_eq_left (by linarith [hs.2]))
      simpa [line, center] using h'
    · have h' := H.half hu hd hl.2 (show L - t ≤ L / 2 by linarith)
        (x := L) (v := -1) (by simp) (by
          intro s hs
          have h₁ : (line L (-1) s).re = L - s := by simp [line, sub_eq_add_neg]
          rw [h₁, depth, sub_sub_cancel]
          exact min_eq_right (by linarith [hs.2]))
      have he (a : ℝ) : line L (-1) a = (L - a : ℝ) := by simp [line, sub_eq_add_neg]
      rw [he, he, sub_sub_cancel, show L - L / 2 = L / 2 by ring] at h'
      exact h'

include H hu hd in
theorem Exponent.angular {t s : ℝ} (ht : D ≤ depth e t) (hs : |s| ≤ 8) :
    |defect (F.P u) m (line t I s) - defect (F.P u) m t| ≤ 8 * (512 * M / D ^ 2) := by
  have hm := (abs_nonneg _).trans H.1
  have hp (v : ℝ) : line t I v ∈ core e D := by simpa [line, core] using ht
  have he (v : ℝ) : ‖logRate (F.P u) (line t I v) - m‖ ≤ 512 * M / D ^ 2 := by
    refine (H.2 _ hu _ (hp v)).trans ?_
    have h : D ≤ depth e (line t I v).re := hp v
    gcongr
  have hb (a b : ℝ) (hab : a ≤ b) (hw : b - a ≤ 8) := DeepLog.angular m hab hw
    (fun y _ => F.diff _ hu _ (core_inside e hd (hp y)))
    (fun y _ => F.nonzero _ hu _ (core_inside e hd (hp y))) (fun y _ => he y)
  have h₀ : line t I 0 = (t : ℂ) := by simp [line]
  rcases le_total 0 s with h | h
  · simpa only [h₀] using hb 0 s h (by simpa [abs_of_nonneg h] using hs)
  · rw [abs_sub_comm]
    simpa only [h₀] using hb s 0 h (by simpa [abs_of_nonpos h] using hs)

include H hu in
theorem Exponent.to_center (hD : 8 ≤ D) {z : ℂ} (hz : z ∈ core e D) (hi : |z.im| ≤ 8) :
    |defect (F.P u) m z - defect (F.P u) m (center e D)| ≤ 1024 * M / D := by
  have hd : 0 < D := by linarith
  have hm := (abs_nonneg _).trans H.1
  have h₁ := H.angular hu hd hz hi
  have h₂ := H.radial hu hd hz
  have he : line z.re I z.im = z := by apply Complex.ext <;> simp [line]
  rw [he] at h₁
  calc
    _ ≤ |defect (F.P u) m z - defect (F.P u) m z.re| +
        |defect (F.P u) m z.re - defect (F.P u) m (center e D)| := abs_sub_le _ _ _
    _ ≤ 8 * (512 * M / D ^ 2) + 512 * M / D := add_le_add h₁ h₂
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hD (show 0 ≤ 512 * M / D ^ 2 by positivity)
      have hi : D * (512 * M / D ^ 2) = 512 * M / D := by field_simp
      rw [hi] at h
      calc
        _ ≤ 512 * M / D + 512 * M / D := add_le_add_left h _
        _ = _ := by ring

end Family

end

end SharpLN.DeepLog
