module

public import PeriodGeometry.Gauge
public import PeriodGeometry.Energy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Uniform growth control on the logarithmic cover

Move each radius less than one out to one, preserving its
argument. There is no increase in the norm when reversing
these movements, once the shift dominates both matrix actions.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes.LogSolution

open Cover

variable {n s l r B T N : ℕ} {R : ℝ}

/-- Only the equation and residue coefficients require a bound.
No size bound on the horizontal section is an input. -/
structure Bounds (Y : LogSolution n s l r R) (B T : ℕ) : Prop where
  left : ∀ j z, z ∈ polydisc n R → ∀ i a, ‖Y.left j z i a‖ ≤ B
  right : ∀ j i a, ‖Y.residue j i a‖ ≤ T

private def push (w : Space n) (j : Fin n) (u : ℂ) := Function.update w j (w j + u)

variable {Y : LogSolution n s l r 16} (hY : Y.Bounds B T) (hN : l*B+r*T ≤ N)

private theorem larger {w : Space n} (hw : w ∈ domain n s 8) : w ∈ domain n s 16 :=
  fun i => (hw i).trans (by norm_num)

include hY hN in
private theorem push_deriv (w : Space n) (j : Fin n) (hj : j.val < s) (u : ℝ)
    (hu : push w j u ∈ domain n s 16) :
    ∃ a : ℝ, 0 ≤ a ∧ HasDerivAt (fun t : ℝ => Energy.square (Y.gauge N (push w j t))) a u := by
  let W := push w j u
  let X := Y.gauge N W
  let A := Y.left j (proj s W)
  let M := Y.residue ⟨j.val,hj⟩
  let F := A*X + ((N : ℂ) • X - X*M)
  have hf : 0 ≤ Energy.pair X F := Energy.shifted_nonneg X A M (hY.left _ _ hu) (hY.right _) hN
  refine ⟨2*Energy.pair X F, by positivity, Energy.deriv (X := fun t => Y.gauge N (push w j t)) ?_⟩
  intro a b
  have h := Y.gauge_deriv N hu j a b
  simp only [rightTerm, hj, ↓reduceDIte] at h
  change HasDerivAt (fun t => Y.gauge N (Function.update W j t) a b) (F a b) (W j) at h
  simp only [W, push, Function.update_self, Function.update_idem] at h
  have hg := h.comp (h := fun t => w j + t) (u : ℂ) ((hasDerivAt_id' (u : ℂ)).const_add (w j))
  simpa only [Function.comp_def, mul_one, push] using hg.comp_ofReal

include hY hN in
private theorem push_one {w : Space n} (hw : w ∈ domain n s 8) (j : Fin n) (hj : j.val < s) :
    ∃ w' ∈ domain n s 8, Energy.square (Y.gauge N w) ≤ Energy.square (Y.gauge N w') ∧
      1 ≤ ‖proj s w' j‖ ∧ ∀ i ≠ j, proj s w' i = proj s w i := by
  by_cases h : 1 ≤ ‖proj s w j‖
  · exact ⟨w, hw, le_rfl, h, fun _ _ => rfl⟩
  have hb : (w j).re ≤ 0 := by
    have hr := le_of_lt (lt_of_not_ge h)
    simpa [proj, hj, Complex.norm_exp, Real.exp_le_one_iff] using hr
  let b := -(w j).re
  have hb' : 0 ≤ b := neg_nonneg.mpr hb
  have he (u : ℝ) : ‖proj s (push w j u) j‖ = Real.exp ((w j).re+u) := by
    simp only [proj, hj, ↓reduceIte, push, Function.update_self, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have hi (u : ℝ) (i : Fin n) (hij : i ≠ j) : proj s (push w j u) i = proj s w i := by
    simp only [proj, push, Function.update_of_ne hij]
  have hm (u : ℝ) (hu : u ∈ Icc 0 b) : push w j u ∈ domain n s 8 := by
    intro i
    by_cases h : i = j
    · subst i
      rw [he]
      have hh : (w j).re+u ≤ 0 := by dsimp [b] at hu; linarith [hu.2]
      exact (Real.exp_le_one_iff.mpr hh).trans_lt (by norm_num)
    · rw [hi u _ h]; exact hw i
  let g := fun u : ℝ => Energy.square (Y.gauge N (push w j u))
  have hd (u) (hu : u ∈ Icc 0 b) : DifferentiableAt ℝ g u ∧ 0 ≤ deriv g u := by
    obtain ⟨a, ha, h⟩ := push_deriv hY hN w j hj u (larger (hm u hu))
    exact ⟨h.differentiableAt, h.deriv.symm ▸ ha⟩
  have hg : MonotoneOn g (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).1.differentiableWithinAt)
    (fun u hu => (hd u (interior_subset hu)).2)
  refine ⟨push w j b, hm b ⟨hb',le_rfl⟩, ?_, ?_, hi b⟩
  · simpa only [g, push, Complex.ofReal_zero, add_zero, Function.update_eq_self] using
      hg ⟨le_rfl,hb'⟩ ⟨hb',le_rfl⟩ hb'
  · simp only [he, b, add_neg_cancel, Real.exp_zero, le_refl]

include hY hN in
theorem push_all {w : Space n} (hw : w ∈ domain n s 8) :
    ∃ w' ∈ domain n s 8, Energy.square (Y.gauge N w) ≤ Energy.square (Y.gauge N w') ∧
      ∀ i : Fin n, i.val < s → 1 ≤ ‖proj s w' i‖ := by
  have h (u : Finset (Fin n)) :
      ∃ w' ∈ domain n s 8, Energy.square (Y.gauge N w) ≤ Energy.square (Y.gauge N w') ∧
        ∀ i ∈ u, i.val < s → 1 ≤ ‖proj s w' i‖ := by
    induction u using Finset.induction_on with
    | empty => exact ⟨w, hw, le_rfl, by simp⟩
    | insert i u hi ih =>
      obtain ⟨v,hv,hvw,hu⟩ := ih
      by_cases hj : i.val < s
      · obtain ⟨z,hz,hzv,hzi,he⟩ := push_one hY hN hv i hj
        refine ⟨z,hz,hvw.trans hzv,fun a ha hs => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hzi
        · rw [he a (fun e => hi (e ▸ ha))]; exact hu a ha hs
      · exact ⟨v,hv,hvw,fun a ha hs => hu a ((Finset.mem_insert.mp ha).resolve_left
          (fun e => hj (e ▸ hs))) hs⟩
  simpa using h Finset.univ

end SharpPeriods.Boxes.LogSolution
