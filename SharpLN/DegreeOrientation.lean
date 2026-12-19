module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import SharpLN.DegreeSides
public import SharpLN.DegreePairs

/-!
# The jump across a regular common face

The sign from the transverse derivative determines whether
the two inverse branches lie on the same side.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter
open scoped Topology

noncomputable section

def polarity (s : ℝ) : ℤ := if 0 < s then 1 else -1

theorem polarity_mul {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    polarity (s*t) = polarity s * polarity t := by
  rcases lt_or_gt_of_ne hs with hs|hs <;> rcases lt_or_gt_of_ne ht with ht|ht <;>
    simp [polarity,mul_pos_iff,hs,ht,hs.not_gt,ht.not_gt]

theorem polarity_neg {s : ℝ} (hs : s ≠ 0) : polarity (-s) = -polarity s := by
  simpa only [neg_one_mul,show polarity (-1) = -1 by norm_num [polarity]] using
    (polarity_mul (s := -1) (by norm_num) hs)

theorem polarity_sq (s : ℝ) : polarity s * polarity s = 1 := by
  by_cases h : 0 < s <;> simp [polarity,h]

theorem polarity_near {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hc : ContinuousAt f x) (hn : f x ≠ 0) : ∀ᶠ y in 𝓝 x, polarity (f y) = polarity (f x) := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact (hc.tendsto.eventually (gt_mem_nhds h)).mono (fun y hy => by simp [polarity,h.not_gt,hy.not_gt])
  · exact (hc.tendsto.eventually (lt_mem_nhds h)).mono (fun y hy => by simp [polarity,h,hy])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : E} {G a b : Set E} {d e : ℤ} {f g : E → ℝ}

omit [NormedSpace ℝ E] in
theorem Matched.symm (h : Matched G x a b d e) : Matched G x b a e d := by
  cases h with
  | full h => exact .full (h.mono fun _ he => he.symm)
  | same h hw => exact .same (h.mono fun _ he => he.symm) (by omega)
  | other h hw => exact .other (h.mono fun _ he => by tauto) hw.symm

theorem match_derivative (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (hx : f x = 0)
    (he : ∀ᶠ z in 𝓝 x, f z = 0 → g z = 0)
    (ha : ∀ᶠ z in 𝓝[G] x, f z ≠ 0 ∧ (z ∈ a ↔ 0 < f z))
    (hb : ∀ᶠ z in 𝓝[G] x, z ∈ b ↔ 0 < g z)
    (hv : 0 < fderiv ℝ f x v) (hw : fderiv ℝ g x v ≠ 0)
    (h : e = -(polarity (fderiv ℝ g x v) * d)) : Matched G x a b d e := by
  rcases lt_or_gt_of_ne hw with hn|hp
  · have hv' : 0 < fderiv ℝ (-g) x v := by
      rw [(hg.differentiableAt one_ne_zero).hasFDerivAt.neg.fderiv]
      exact neg_pos.mpr hn
    have he' : ∀ᶠ z in 𝓝 x, f z = 0 → (-g) z = 0 := he.mono (fun z hz h => by simp [hz h])
    refine .other ?_ (by simpa [polarity,hn.not_gt] using h)
    filter_upwards [ha,hb,(cooriented hf hg.neg hx he' hv hv').filter_mono nhdsWithin_le_nhds] with z h₁ h₂ h₃
    have h₄ : 0 ≤ f z ↔ 0 ≤ -g z := h₃.2
    rw [h₁.2,h₂,not_lt,← neg_nonneg,← h₄]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h h₁.1.symm⟩
  · refine .same ?_ (by simpa [polarity,hp] using h)
    filter_upwards [ha,hb,(cooriented hf hg hx he hv hp).filter_mono nhdsWithin_le_nhds] with z h₁ h₂ h₃
    exact h₁.2.trans (h₃.1.trans h₂.symm)

end

end SharpLN.FiberDescent.Degree
