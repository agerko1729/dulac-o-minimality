module

public import SharpLN.Thom
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signs on either side of a root

Equal derivative signs through the common degree bound imply
equal one-sided signs. The two displacements need only have the
same direction. Their lengths may be different.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter Polynomial
open scoped Topology

theorem SignsEq.neg_iff {a b : ℝ} (h : SignsEq a b) : (a < 0 ↔ b < 0) := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, h.1, ne_eq, ne_eq, h.2]

theorem SignsEq.mul {a b x y : ℝ} (h : SignsEq a b) (g : SignsEq x y) :
    SignsEq (a*x) (b*y) := by
  constructor
  · rw [mul_pos_iff, mul_pos_iff, h.1, h.neg_iff, g.1, g.neg_iff]
  · rw [mul_eq_zero, mul_eq_zero, h.2, g.2]

private theorem displacement (p : Polynomial ℝ) (x e : ℝ) (h : p.eval x = 0) {a : ℝ} (ha : 0 < a) :
    ∃ u ∈ Ioo 0 a, p.eval (x+e*a) = a*(p.derivative.eval (x+e*u)*e) := by
  let f := fun u => p.eval (x+e*u)
  let g := fun u => p.derivative.eval (x+e*u)*e
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    have hx : HasDerivAt (fun v => x+e*v) e u := by
      simpa using (((hasDerivAt_id' u).const_mul e).const_add x)
    exact (p.hasDerivAt _).comp u hx
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g ha hc.continuousOn (fun u _ => hd u)
  simp only [f, mul_zero, add_zero, h, sub_zero] at he
  exact ⟨u, hu, ((eq_div_iff ha.ne').mp he).symm.trans (mul_comm _ _)⟩

theorem side (p q : Polynomial ℝ) (d : ℕ) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (x y e : ℝ) (h : ∀ j ≤ d, SignsEq ((derivative^[j] p).eval x) ((derivative^[j] q).eval y)) :
    ∃ r > 0, ∀ a ∈ Ioo 0 r, ∀ b ∈ Ioo 0 r, SignsEq (p.eval (x+e*a)) (q.eval (y+e*b)) := by
  induction d generalizing p q with
  | zero =>
    rw [eq_C_of_natDegree_le_zero hp, eq_C_of_natDegree_le_zero hq] at h ⊢
    exact ⟨1, zero_lt_one, fun _ _ _ _ => by simpa using h 0 le_rfl⟩
  | succ d ih =>
    have h₀ : SignsEq (p.eval x) (q.eval y) := h 0 (by omega)
    by_cases he : p.eval x = 0
    · obtain ⟨r, hr, hm⟩ := ih p.derivative q.derivative
        ((natDegree_derivative_le p).trans (by omega))
        ((natDegree_derivative_le q).trans (by omega))
        (fun j hj => h (j+1) (by omega))
      refine ⟨r, hr, fun a ha b hb => ?_⟩
      obtain ⟨u, hu, hpu⟩ := displacement p x e he ha.1
      obtain ⟨v, hv, hqv⟩ := displacement q y e (h₀.2.mp he) hb.1
      rw [hpu, hqv]
      have hs : SignsEq a b := ⟨iff_of_true ha.1 hb.1, iff_of_false ha.1.ne' hb.1.ne'⟩
      exact hs.mul ((hm u ⟨hu.1, hu.2.trans ha.2⟩ v ⟨hv.1, hv.2.trans hb.2⟩).mul (SignsEq.refl _))
    · have near (f : Polynomial ℝ) (z : ℝ) (hz : f.eval z ≠ 0) :
          ∀ᶠ t in 𝓝 (0 : ℝ), SignsEq (f.eval z) (f.eval (z+e*t)) := by
        have ht : Tendsto (fun t => f.eval (z+e*t)) (𝓝 0) (𝓝 (f.eval z)) := by
          simpa using (show Continuous (fun t => f.eval (z+e*t)) from
            f.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).tendsto 0
        exact ht.eventually (SignsEq.near hz)
      obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp ((near p x he).and (near q y (h₀.2.not.mp he)))
      refine ⟨r, hr, fun a ha b hb => ?_⟩
      have ha' : dist a 0 < r := by simpa [abs_of_pos ha.1] using ha.2
      have hb' : dist b 0 < r := by simpa [abs_of_pos hb.1] using hb.2
      exact (hh ha').1.symm.trans (h₀.trans (hh hb').2)

end SharpLN.Delineation
