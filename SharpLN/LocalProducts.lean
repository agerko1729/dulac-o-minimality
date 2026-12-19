module

public import SharpLN.LocalValency
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Restricting a product chain to one buffered disc

In a logarithmic coordinate the center is multiplied by an
exponential, so no reciprocal radius enters the new chain.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.LocalDisc

noncomputable section

open SharpLN.Polynomial MvPolynomial

variable {ι : Type*} [DecidableEq ι] (A : Product ι) (z : ι → ℂ) (i : ι) (h : ℝ)

def speed (h : ℝ) : ℂ := (h / 8 : ℝ)

def moving (t : ℂ) : ℂ :=
  if i ∈ A.euler then z i * Complex.exp (speed h * t) else z i + speed h * t

def curve (t : ℂ) := Function.update z i (moving A z i h t)

@[simp] theorem curve_zero : curve A z i h 0 = z := by simp [curve, moving]

def coeff (j : ι) : ℂ := if j = i then speed h else 0

theorem curve_deriv (j : ι) (t : ℂ) :
    HasDerivAt (fun v => curve A z i h v j)
      (coeff i h j * A.frame (curve A z i h t) j) t := by
  by_cases he : j = i
  · subst j
    have hv := (hasDerivAt_id' t).const_mul (speed h)
    by_cases hi : i ∈ A.euler
    · simpa [curve, moving, coeff, Product.frame, hi, mul_assoc, mul_comm, mul_left_comm]
        using hv.cexp.const_mul (z i)
    · simpa [curve, moving, coeff, Product.frame, hi] using hv.const_add (z i)
  · simpa [curve, coeff, he, Function.update_of_ne he] using hasDerivAt_const t (z j)

theorem speed_norm (hh : 0 < h) : ‖speed h‖ = h / 8 := by
  unfold speed
  exact Complex.norm_of_nonneg (by positivity)

theorem inside (hh : 0 < h) (hz : z ∈ A.P (Real.exp (h / 2))) {t : ℂ} (ht : ‖t‖ < 2) :
    curve A z i h t ∈ A.P (Real.exp h) := by
  let s := speed h * t
  have hs : ‖s‖ ≤ h / 2 := by
    rw [show s = speed h * t from rfl, norm_mul, speed_norm _ hh]
    have := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ h / 8 by positivity)
    linarith
  have hb := abs_le.mp ((Complex.abs_re_le_norm s).trans hs)
  have he : Real.exp h = Real.exp (h / 2) * Real.exp (h / 2) := by
    rw [← Real.exp_add, add_halves]
  have hv := A.K_subset_P (Real.exp_lt_exp.mpr (half_lt_self hh)) (A.P_subset_K _ hz)
  constructor
  · intro j
    by_cases heq : j = i
    · subst j
      rw [curve, Function.update_self, moving]
      split
      · change ‖z i * Complex.exp s‖ < _
        rw [norm_mul, Complex.norm_exp, he]
        exact (mul_lt_mul_of_pos_right (hz.1 i) (Real.exp_pos _)).trans_le
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.2) (Real.exp_pos _).le)
      · change ‖z i + s‖ < _
        refine ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hz.1 i) hs)).trans_le ?_
        rw [he]
        have hu := Real.add_one_le_exp (h / 2)
        have hp : 1 ≤ Real.exp (h / 2) := Real.one_le_exp_iff.mpr (by positivity)
        linarith [mul_le_mul_of_nonneg_left hu (Real.exp_pos (h / 2)).le,
          mul_le_mul_of_nonneg_right hp (show 0 ≤ h / 2 by positivity)]
    · simpa [curve, Function.update_of_ne heq] using hv.1 j
  · intro j hj
    by_cases heq : j = i
    · subst j
      rw [curve, Function.update_self, moving, ite_eq_left hj]
      change A.inner i < Real.exp h * ‖z i * Complex.exp s‖
      rw [norm_mul, Complex.norm_exp, mul_comm ‖z i‖, ← mul_assoc, ← Real.exp_add]
      exact (hz.2 i hj).trans_le (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
        (norm_nonneg _))
    · simpa [curve, Function.update_of_ne heq] using hv.2 j hj

variable [Fintype ι]

def map (u : LN.Space 1) := curve A z i h (u 0)

omit [Fintype ι] in
theorem map_eq (u : LN.Space 1) (k : Fin 1) (j : ι) :
    Disc.unit.D k (fun x => map A z i h x j) u = coeff i h j * A.frame (map A z i h u) j := by
  rw [Fin.eq_zero k]
  simpa [Product.D, Disc.unit, map] using (curve_deriv A z i h j (u 0)).deriv

variable {A z h} {B : ℕ}

structure Budget (A : Product ι) (z : ι → ℂ) (h : ℝ) (B : ℕ) : Prop where
  positive : 0 < h
  upper : h ≤ 1
  gap : 1 / h ≤ B
  enlarged : Real.exp h ≤ B
  dim_le : Fintype.card ι ≤ B
  size : 2 ≤ B
  center : z ∈ A.P (Real.exp (h / 2))

variable (b : Budget A z h B)

include b in
theorem Budget.norm (j : ι) : ‖coeff i h j‖ ≤ B := by
  unfold coeff
  split
  · rw [speed_norm _ b.positive]
    linarith [show (2 : ℝ) ≤ B by exact_mod_cast b.size, b.upper]
  · simp

def label (ι : Type*) [Fintype ι] : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

def rule (A : Product ι) (i : ι) (h : ℝ) (j : ι) : Poly (Fin 1) (Fintype.card ι) :=
  C (coeff i h j) * if j ∈ A.euler then X (.inr (label ι j)) else 1

/-- This includes the frozen coordinates as constant entries. -/
def chain : Chain Disc.unit 2 (Fintype.card ι) B where
  format_ge := b.size
  dim_le := by simpa using (show 1 ≤ B by have := b.size; omega)
  length_le := b.dim_le
  enlarged := by norm_num
  gap_le := by norm_num; have := b.size; omega
  val u q := map A z i h u ((label ι).symm q)
  rule _ q := rule A i h ((label ι).symm q)
  holomorphic u _ := by
    apply differentiableAt_pi.mpr
    intro q
    have hv : DifferentiableAt ℂ (fun x : LN.Space 1 => x 0) u := differentiableAt_apply _ _
    exact (curve_deriv A z i h ((label ι).symm q) (u 0)).differentiableAt.comp u hv
  bounded _ hu q := ((inside A z i h b.positive b.center (hu.1 0)).1 _).le.trans b.enlarged
  degree_le _ q := by
    unfold rule
    split
    · exact (totalDegree_mul _ _).trans (by simp; have := b.size; omega)
    · simp
  norm_le _ q := by
    unfold rule
    split
    · exact (norm₁_mul_le _ _).trans (by simpa using Budget.norm i b ((label ι).symm q))
    · simpa using Budget.norm i b ((label ι).symm q)
  ode u _ t q := by
    rw [map_eq]
    by_cases he : (label ι).symm q ∈ A.euler <;> simp [rule, onGraph, Product.frame, he]

def chart : FrameChart Disc.unit 2 (A.P (Real.exp h)) A.frame (Fintype.card ι) B where
  chain := chain i b
  map := map A z i h
  coord := label ι
  entry _ _ := by simp [chain]
  into _ hu := inside A z i h b.positive b.center (hu.1 0)
  multiplier _ j := C (coeff i h j)
  degree_le _ _ := by simp
  norm_le _ j := by simpa using Budget.norm i b j
  frame_eq u _ t j := by
    simpa only [onGraph, eval_C] using map_eq A z i h u t j

include b in
theorem local_derivative {F : (ι → ℂ) → ℂ} (hF : DifferentiableAt ℂ F z) :
    deriv (F ∘ curve A z i h) 0 = speed h * A.D i F z := by
  have he : map A z i h 0 = z := curve_zero _ _ _ _
  have hd : DifferentiableAt ℂ (map A z i h) 0 :=
    (chart i b).diff (by simpa using (Disc.lifted (show ‖(0 : ℂ)‖ < 2 by norm_num)))
  have ht := frame_comp hd (he.symm ▸ hF) (0 : Fin 1) (coeff i h) (A.frame (map A z i h 0))
    (map_eq A z i h 0 0)
  rw [he] at ht
  simp only [coeff, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at ht
  change _ = speed h * A.D i F z at ht
  simpa [Product.D, Disc.unit, map, Function.comp_def] using ht

variable {m k d N : ℕ} (G : Chain A (Real.exp h) m k) (H : Poly ι m)

include b in
/-- The arbitrary output coefficients do not enter either
the one-variable count or the resulting derivative bound. -/
theorem logarithmic (hd : H.totalDegree ≤ d) (hn : ∀ x ∈ A.P (Real.exp h), onGraph H G.val x ≠ 0)
    (hb : ∀ t, RegularCounts 1 0 (FrameChart.format B k) d t → t ≤ N) :
    ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖ ≤ 4096 * (B : ℝ) * (N + 1) := by
  let T := chart i b
  let K := T.pull G.framed
  let Q := FrameChart.subst T.right H
  have hdeg : Q.totalDegree ≤ d := (FrameChart.degree_subst_le _ _).trans hd
  have he (u) : onGraph Q K.val u = onGraph H G.val (T.map u) := T.pull_output _ _ _
  have hneq : ∀ u ∈ Disc.unit.P 2, onGraph Q K.val u ≠ 0 := by
    intro u hu
    rw [he]
    exact hn _ (T.into hu)
  have hA : z ∈ A.P (Real.exp h) := by
    simpa using inside A z i h b.positive b.center (show ‖(0 : ℂ)‖ < 2 by norm_num)
  have ht := Disc.log_bound K Q hdeg hneq hb
  have hs : Disc.scalar K Q = onGraph H G.val ∘ curve A z i h := funext fun t => he (Disc.lift t)
  rw [hs, local_derivative i b (G.onGraph_diff H hA), Function.comp_apply, curve_zero,
    mul_div_assoc, norm_mul, speed_norm _ b.positive] at ht
  have hu : 64 * Real.pi * (N + 1) ≤ 512 * ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
  have hg := (div_le_iff₀ b.positive).mp b.gap
  let Q' := ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖
  calc
    Q' ≤ ((B : ℝ) * h) * Q' := le_mul_of_one_le_left (norm_nonneg _) hg
    _ ≤ _ := by
      have hv := mul_le_mul_of_nonneg_left (ht.trans hu) (Nat.cast_nonneg (α := ℝ) B)
      unfold Q'
      linarith

end

end SharpLN.Annular.LocalDisc
