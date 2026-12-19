module

public import SharpLN.ConstantProduct
public import SharpLN.WallMargins
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Original format bounds for extension and enlargement

The charged data bound every extended radius from above. In
particular no reciprocal radius has to occur in the format of a
coordinate entry. The original gap budget also pays for the
error tolerance used in the affine wall construction.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

noncomputable section

open MvPolynomial SharpLN.Polynomial

theorem Polynomial.norm_eval_le {σ : Type*} (p : MvPolynomial σ ℂ) {x : σ → ℂ} {L : ℝ}
    (hL : 1 ≤ L) (hx : ∀ i, ‖x i‖ ≤ L) : ‖eval x p‖ ≤ norm₁ p * L ^ p.totalDegree := by
  let q := fun i => (C (x i) : MvPolynomial σ ℂ)
  have he : eval₂ C q p = C (eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr => simp [hp, hr]
    | mul_X p i hp => simp [hp, q]
  have ht := norm₁_subst_le p q hL (fun i => (norm₁_C _).le.trans (hx i))
  rwa [he, norm₁_C] at ht

namespace LN

variable {n c t f : ℕ} {C : Cell n} {p : Space n → ℂ}

def outputBound (f : ℕ) : ℕ := f * (1 + f) ^ f

theorem outputBound_primrec : Primrec outputBound :=
  Primrec.nat_mul.comp .id ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp
    (Primrec.nat_add.comp (.const 1) .id) .id)

theorem FunctionBudget.output_bound (h : FunctionBudget C c p t) (hf : t ≤ f)
    {z : Space n} (hz : z ∈ C.domain) : ‖p z‖ ≤ outputBound f := by
  have htf : (t : ℝ) ≤ f := Nat.cast_le.mpr hf
  have hL : (1 : ℝ) ≤ 1 + f := le_add_of_nonneg_right (Nat.cast_nonneg f)
  simp only [outputBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  by_cases hn : n = 0
  · rw [FunctionBudget, ite_eq_left hn] at h
    exact ((h _ hz).trans htf).trans (le_mul_of_one_le_right (Nat.cast_nonneg f) (one_le_pow₀ hL))
  rw [FunctionBudget, ite_eq_right hn] at h
  obtain ⟨N, G, P, he, hc⟩ := h
  have hw := G.sup_nonneg.trans G.sup_le_weight
  have hnorm := norm₁_nonneg P
  have hd := Nat.cast_nonneg (α := ℝ) P.totalDegree
  have hc' := Nat.cast_nonneg (α := ℝ) c
  have hdeg : P.totalDegree ≤ f := (Nat.cast_le (α := ℝ)).mp (by linarith)
  have hv (j) : ‖G.value z j‖ ≤ 1 + (f : ℝ) := by
    linarith [G.bounded z hz j, G.sup_le_weight]
  rw [he z hz]
  exact (Polynomial.norm_eval_le P hL hv).trans (mul_le_mul (by linarith)
    (pow_le_pow_right₀ hL hdeg) (by positivity) (Nat.cast_nonneg f))

theorem Fiber.coordinate_bound {F : Fiber n} (h : F.budget C c t) (hf : t ≤ f)
    {z : Space n} (hz : z ∈ C.domain) {w : ℂ} (hw : F.contains z w) : ‖w‖ ≤ outputBound f := by
  cases F with
  | point => rw [show w = 0 from hw, norm_zero]; positivity
  | disc => exact le_trans (le_of_lt hw) (FunctionBudget.output_bound h hf hz)
  | punctured => exact hw.2.le.trans (FunctionBudget.output_bound h hf hz)
  | annulus =>
    obtain ⟨i, j, _, hr, hij⟩ := h
    exact hw.2.le.trans (hr.output_bound (by omega) hz)

theorem Cell.coordinate_bound (h : C.budget t) (hf : t ≤ f) {z : Space n} (hz : z ∈ C.domain)
    (j : Fin n) : ‖z j‖ ≤ outputBound f := by
  induction C generalizing t with
  | nil => exact j.elim0
  | snoc C F ih =>
    obtain ⟨_, c, u, hc, hu, hcu⟩ := h
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact F.coordinate_bound hu (by omega) hz.1 hz.2
    · exact ih hc (by omega) hz.1 i

/-- The nullary cell can always be charged one. At positive arity
the function cost includes the cell cost. -/
theorem GraphBudget.cell_budget {δ : ℝ} (h : GraphBudget C δ p f) :
    ∃ c ≤ f, (C.extend δ).budget c := by
  have ha := arity_le_graph_budget h
  obtain ⟨_, hd, _, _, _, c, t, hc, hp, ht⟩ := h
  by_cases hn : n = 0
  · subst n
    cases C
    exact ⟨1, ha, le_rfl⟩
  rw [FunctionBudget, ite_eq_right hn] at hp
  obtain ⟨N, G, P, _, hcost⟩ := hp
  refine ⟨c, (Nat.cast_le (α := ℝ)).mp ?_, hc⟩
  have hgap : 0 ≤ 1 / (1 - δ) := by positivity
  linarith [G.sup_le_weight, G.sup_nonneg, norm₁_nonneg P, Nat.cast_nonneg (α := ℝ) P.totalDegree]

theorem GraphBudget.coordinate_bound {δ : ℝ} (h : GraphBudget C δ p f)
    {z : Space n} (hz : z ∈ (C.extend δ).domain) (j : Fin n) : ‖z j‖ ≤ outputBound f := by
  obtain ⟨c, hf, hc⟩ := h.cell_budget
  exact Cell.coordinate_bound hc hf hz j

def tolerance (f : ℕ) : ℝ := 1 / (32 * f)

theorem GraphBudget.slack {δ : ℝ} (h : GraphBudget C δ p f) :
    0 < tolerance f ∧ 4 * tolerance f < -Real.log δ := by
  have hf : 0 < (f : ℝ) := Nat.cast_pos.mpr (by have := arity_le_graph_budget h; omega)
  obtain ⟨hd, hd', _, _, _, _, t, _, _, ht⟩ := h
  have hp : 1 / (1 - δ) ≤ (f : ℝ) := (le_add_of_nonneg_left (Nat.cast_nonneg t)).trans ht
  have he : 1 / (f : ℝ) ≤ 1 - δ := (div_le_iff₀ hf).mpr (by
    simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hd')).mp hp)
  have htol : 4 * tolerance f < 1 / (f : ℝ) := by
    rw [tolerance, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hf]
    linarith
  exact ⟨by unfold tolerance; positivity, by linarith [Real.log_le_sub_one_of_pos hd]⟩

end LN

namespace Walls

/-- A common integer budget for the reciprocal gap of the new
annular product. The input bounds the old reciprocal log margin,
the dimension, the wall slopes and the original format. -/
def gapBound (B : ℕ) : ℕ :=
  (1 + (B + 1) * (10 * (B + 1) * (B + 1))) * (2 * B + 64 * B * (1 + B * B))

theorem gapBound_primrec : Primrec gapBound :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp .succ
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .succ) .succ)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .id)
        (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp .id .id))))

theorem inverse_margin {n M B f : ℕ} {h : ℝ} (hh : 0 < h) (hf : 0 < f)
    (h₁ : 1 / h ≤ (B : ℝ)) (h₂ : n ≤ B) (h₃ : M ≤ B) (h₄ : f ≤ B) :
    1 / margin n M h (LN.tolerance f) ≤ gapBound B := by
  let S := stretch n M
  have hs : 0 ≤ S := by unfold S stretch bound; positivity
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ht : 0 < LN.tolerance f := by unfold LN.tolerance; positivity
  let q := margin n M h (LN.tolerance f)
  have hq := (margin_bounds (n := n) (Int.natCast_nonneg M) hh ht).1
  have hb : 1 / q ≤ (1 + S) * (2 * (B : ℝ) + 64 * f * (1 + n * (M : ℝ))) := by
    have hq' : q = h / (2 * (1 + S)) ∨
        q = LN.tolerance f / (2 * (1 + n * ((M : ℤ) : ℝ)) * (1 + S)) := min_choice _ _
    rcases hq' with he | he <;> rw [he, one_div_div]
    · rw [div_eq_mul_one_div]
      calc
        _ ≤ 2 * (1 + S) * B := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ ≤ _ := by rw [mul_comm 2, mul_assoc]; gcongr; exact le_add_of_nonneg_right (by positivity)
    · rw [LN.tolerance, div_div_eq_mul_div, div_one, Int.cast_natCast]
      calc
        _ = (1 + S) * (64 * (f : ℝ) * (1 + n * (M : ℝ))) := by unfold S; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  refine hb.trans ?_
  unfold gapBound S stretch bound
  push_cast
  gcongr

theorem annular_gap {n M B f : ℕ} {h : ℝ} (hh : 0 < h) (hf : 0 < f)
    (h₁ : 1 / h ≤ (B : ℝ)) (h₂ : n ≤ B) (h₃ : M ≤ B) (h₄ : f ≤ B) :
    let l := Real.exp (margin n M h (LN.tolerance f))
    1 < l ∧ 1 / (l - 1) ≤ gapBound B := by
  let q := margin n M h (LN.tolerance f)
  have hq : 0 < q := (margin_bounds (Int.natCast_nonneg M) hh
    (show 0 < LN.tolerance f by unfold LN.tolerance; positivity)).1
  exact ⟨Real.one_lt_exp_iff.mpr hq, (one_div_le_one_div_of_le hq
    (show q ≤ Real.exp q - 1 by linarith [Real.add_one_le_exp q])).trans
    (inverse_margin hh hf h₁ h₂ h₃ h₄)⟩

end Walls

end

end SharpLN
