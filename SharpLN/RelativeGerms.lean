module

public import SharpLN.IntrinsicChains

/-!
# Derivatives of germs relative to a cell

For a nonzero standard derivative the corresponding coordinate
line stays in the cell locally. A zero frame entry makes the
choice of derivative immaterial. The weighted equations therefore
depend only on the relative germs of the functions.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Set Function Filter
open scoped Topology

noncomputable section

variable {n N c k : ℕ} {B : Cell n} {z : Space n} {i : Fin n} {f g : Space n → ℂ}

private theorem axis_cont (z : Space n) (i : Fin n) :
    Tendsto (update z i) (𝓝 (z i)) (𝓝 z) := by
  have hc : Continuous (update z i) := continuous_const.update i continuous_id
  simpa only [update_eq_self] using hc.tendsto (z i)

theorem Cell.axis_near (hc : B.budget c) (hz : z ∈ B.domain) (hi : B.frame z i ≠ 0) :
    update z i ⁻¹' B.domain ∈ 𝓝 (z i) := by
  have h := (B.mask_or_frame z i).resolve_right hi
  filter_upwards [(axis_cont z i).eventually (Cell.freeze_near hc hz)] with t ht
  change update z i t ∈ B.domain
  rw [← Cell.freeze_update hz h t]
  exact ht

theorem Cell.weighted_derivWithin (hc : B.budget c) (hz : z ∈ B.domain) (i : Fin n) :
    B.frame z i * derivWithin (fun t => f (update z i t)) (update z i ⁻¹' B.domain) (z i) =
      B.frame z i * deriv (fun t => f (update z i t)) (z i) := by
  by_cases hi : B.frame z i = 0
  · rw [hi,zero_mul,zero_mul]
  rw [derivWithin_of_mem_nhds (Cell.axis_near hc hz hi)]

theorem Cell.weighted_deriv_congr (hc : B.budget c) (hz : z ∈ B.domain)
    (he : f =ᶠ[𝓝[B.domain] z] g) (i : Fin n) :
    B.frame z i * deriv (fun t => f (update z i t)) (z i) =
      B.frame z i * deriv (fun t => g (update z i t)) (z i) := by
  by_cases hi : B.frame z i = 0
  · rw [hi,zero_mul,zero_mul]
  have ht : Tendsto (update z i) (𝓝 (z i)) (𝓝[B.domain] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨axis_cont z i,Cell.axis_near hc hz hi⟩
  exact congrArg (B.frame z i * ·) (he.comp_tendsto ht).deriv_eq

/-- Holomorphy can be expressed by analytic germs at the
points of the cell with only relative agreement. -/
def Cell.hasLocalGerms (B : Cell n) (f : Space n → ℂ) : Prop :=
  ∀ z ∈ B.domain, ∃ g : Space n → ℂ, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[B.domain] z] g

theorem Cell.hasLocalGerms_iff (hb : B.budget c) :
    B.hasLocalGerms f ↔ AnalyticOn ℂ f B.domain := by
  constructor
  · intro h z hz
    obtain ⟨g,hg,he⟩ := h z hz
    exact hg.analyticWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin hz)
  · intro h z hz
    refine ⟨f ∘ B.freeze,Cell.analytic_freeze hb h z hz,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg f (Cell.freeze_eq hw).symm

/-- A global representative on the surrounding space imposes
no compatibility outside the cell. -/
theorem FunctionBudget.congr_domain (h : FunctionBudget B c f k) (he : EqOn f g B.domain) :
    FunctionBudget B c g k := by
  by_cases hn : n = 0
  · rw [FunctionBudget,ite_eq_left hn] at h ⊢
    exact fun z hz => by rw [← he hz]; exact h z hz
  rw [FunctionBudget,ite_eq_right hn] at h ⊢
  obtain ⟨N,G,p,h,hb⟩ := h
  exact ⟨N,G,p,fun z hz => (he hz).symm.trans (h z hz),hb⟩

end

end SharpLN.LN
