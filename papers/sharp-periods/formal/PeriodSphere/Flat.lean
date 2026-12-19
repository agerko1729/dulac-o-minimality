module

public import PeriodSphere.Presentation

@[expose] public section

/-!
# Ordinary integral cycles and unique transport on sign parts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n : ℕ}

/-- The explicit singular representative has integral coefficients. -/
theorem orientation_sign (e : Orthant n) : orientation e = 1 ∨ orientation e = -1 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp ((orientation_sq e).trans (one_pow 2).symm)

theorem integer_weights (n : ℕ) : ∃ w : Orthant n → ℤ,
    (∀ i, w i = 1 ∨ w i = -1) ∧ chain n = ∑ i, (w i : ℂ) • atom (chart i) := by
  have h (i : Orthant n) : ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ (orientation i : ℂ) = (w : ℂ) := by
    rcases orientation_sign i with h|h
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
    exact ⟨-1,Or.inr rfl,by simp [h]⟩
  choose w hw he using h
  exact ⟨w,hw,by simp only [chain,he]⟩

namespace System

variable {a q : ℕ} (P : System a n q)

/-- On each sign part the family is a topological product with
jointly continuous inverse. The same cycle varies continuously
across different sign parts. -/
theorem subdivision : ∃ N, Triangulating.Models (sourceFrame (n := n) (q := q)) P.bundle P.branch N := by
  obtain ⟨u,hu⟩ := P.branch_test
  obtain ⟨d,hd⟩ := P.system_signs
  let N := u+d+(a+a)+width n q
  refine ⟨N,Triangulating.models ?_ (hd.mono ?_) (P.boundary_signs N) (hu.mono ?_) (fun _ _ => isClosed_empty)⟩
  all_goals unfold N width; omega

theorem travels_iff {W : Set (Space a)} (T : Product P.bundle W)
    (hW : W ⊆ P.branch) {s t : Space a} (γ : Path s t) (hγ : ∀ i, γ i ∈ W)
    (hs : s ∈ P.branch) (ht : t ∈ P.branch) (c : (singular n).obj (P.bundle.fiber t)) :
    P.bundle.Travels γ (singular n) (P.cycle ⟨s,hs⟩) c ↔ c = P.cycle ⟨t,ht⟩ := by
  have h := P.travel γ (fun i => hW (hγ i)) hs ht
  have hs' : s ∈ W := by simpa using hγ 0
  have ht' : t ∈ W := by simpa using hγ 1
  exact ⟨fun hc => (T.endpoint γ hγ hs' ht' hc).trans (T.endpoint γ hγ hs' ht' h).symm,fun he => he.symm ▸ h⟩

end System
end SharpPeriods.Sphere
