module

public import SharpLN.RootCoincidence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Thom's lemma on the real line

If the derivatives through the degree of a polynomial have
prescribed signs, the corresponding fiber is order connected.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Polynomial

variable {a b c : ℝ}

private theorem between (h : SignsEq a c) (hb : b ∈ Icc a c) : SignsEq a b := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hc : c < 0 := lt_of_le_of_ne (le_of_not_gt (mt h.1.mpr ha.not_gt)) (mt h.2.mpr ha.ne)
    have he := hb.2.trans_lt hc
    exact ⟨iff_of_false ha.not_gt he.not_gt, iff_of_false ha.ne he.ne⟩
  · have hc := h.2.mp ha
    have he : a = b := le_antisymm hb.1 (by rw [ha, ← hc]; exact hb.2)
    rw [he]
    exact SignsEq.refl _
  · have he := ha.trans_le hb.1
    exact ⟨iff_of_true ha he, iff_of_false ha.ne' he.ne'⟩

theorem thom (p : Polynomial ℝ) (d : ℕ) (hd : p.natDegree ≤ d)
    (he : ∀ j ≤ d, SignsEq ((derivative^[j] p).eval a) ((derivative^[j] p).eval c))
    (hb : b ∈ Icc a c) : SignsEq (p.eval a) (p.eval b) := by
  induction d generalizing p b with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hd, eval_C, eval_C]
    exact SignsEq.refl _
  | succ d ih =>
    have h : SignsEq (p.eval a) (p.eval c) := he 0 (by omega)
    have hk : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
    have hv : ∀ x ∈ Icc a c, SignsEq (p.derivative.eval a) (p.derivative.eval x) := by
      intro x hx
      exact ih _ hk (fun j hj => he (j+1) (by omega)) hx
    have ha : a ∈ Icc a c := ⟨le_rfl, hb.1.trans hb.2⟩
    have hc : c ∈ Icc a c := ⟨hb.1.trans hb.2, le_rfl⟩
    by_cases hp : 0 < p.derivative.eval a
    · have hmono : MonotoneOn (fun x => p.eval x) (Icc a c) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) p.continuous.continuousOn
          p.differentiable.differentiableOn
        intro x hx
        rw [(p.hasDerivAt x).deriv]
        exact ((hv x (interior_subset hx)).1.mp hp).le
      exact between h ⟨hmono ha hb hb.1, hmono hb hc hb.2⟩
    · have hanti : AntitoneOn (fun x => p.eval x) (Icc a c) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) p.continuous.continuousOn
          p.differentiable.differentiableOn
        intro x hx
        rw [(p.hasDerivAt x).deriv]
        exact le_of_not_gt (mt (hv x (interior_subset hx)).1.mpr hp)
      exact h.trans (between h.symm ⟨hanti hb hc hb.2, hanti ha hb hb.1⟩)

end SharpLN.Delineation
