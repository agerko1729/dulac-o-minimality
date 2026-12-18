module

public import SharpLN.PathJet
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Polynomial trajectory tests in Theorem 3.1

The entries of the vector field and the test are real polynomials.
Constant parameters can be included as extra variables with zero
velocity. Thus the parameters are frozen during differentiation.
-/

namespace SharpLN.PathPolynomial

open MvPolynomial Set Filter Topology
open scoped BigOperators

set_option autoImplicit false

noncomputable section

variable {ι : Type*}

/-- Differentiation can only lower the degree of each monomial. -/
theorem partial_degree (i : ι) (p : MvPolynomial ι ℝ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro s hs
  have hc := mem_support_iff.mp hs
  rw [coeff_pderiv] at hc
  have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at ht
  exact (Nat.le_add_right _ _).trans ht

variable [Fintype ι]

/-- Differentiate the polynomial along a fixed polynomial vector field. -/
def diff (V : ι → MvPolynomial ι ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ i, pderiv i p * V i

theorem diff_add (V : ι → MvPolynomial ι ℝ) (p q : MvPolynomial ι ℝ) :
    diff V (p + q) = diff V p + diff V q := by
  simp only [diff, map_add, add_mul, Finset.sum_add_distrib]

theorem diff_mul (V : ι → MvPolynomial ι ℝ) (p q : MvPolynomial ι ℝ) :
    diff V (p*q) = diff V p * q + p * diff V q := by
  simp only [diff, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diff_X (V : ι → MvPolynomial ι ℝ) (i : ι) : diff V (X i) = V i := by
  classical
  unfold diff
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self, one_mul]
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm, zero_mul]
  · simp

theorem diff_degree (V : ι → MvPolynomial ι ℝ) (d : ℕ)
    (hV : ∀ i, (V i).totalDegree ≤ d) (p : MvPolynomial ι ℝ) :
    (diff V p).totalDegree ≤ p.totalDegree + d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (partial_degree _ _) (hV i))

/-- Chain rule along a path, expressed entirely by polynomial evaluations. -/
theorem path_derivative (V : ι → MvPolynomial ι ℝ) (w : ℝ → ι → ℝ) (t : ℝ)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (eval (w t) (V i)) t) (p : MvPolynomial ι ℝ) :
    HasDerivAt (fun s => eval (w s) p) (eval (w t) (diff V p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [diff] using hasDerivAt_const t a
  | add p q hp hq =>
    simpa only [eval_add, diff_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [eval_mul, eval_X, eval_add, diff_mul, diff_X] using hp.fun_mul (hw i)

/-- Formal polynomial jet of order `n`. -/
def test (V : ι → MvPolynomial ι ℝ) (p : MvPolynomial ι ℝ) : ℕ → MvPolynomial ι ℝ
  | 0 => p
  | n+1 => diff V (test V p n)

theorem test_degree (V : ι → MvPolynomial ι ℝ) (d : ℕ)
    (hV : ∀ i, (V i).totalDegree ≤ d) (p : MvPolynomial ι ℝ) (n : ℕ) :
    (test V p n).totalDegree ≤ p.totalDegree + n*d := by
  induction n with
  | zero => simp [test]
  | succ n ih =>
    rw [test, Nat.succ_mul, ← Nat.add_assoc]
    exact (diff_degree V d hV _).trans (Nat.add_le_add_right ih d)

/-- The degree bound in §3 for a bracket coefficient and a field whose
velocity parameters are extra variables. -/
theorem path_test_bound (V : ι → MvPolynomial ι ℝ) (p : MvPolynomial ι ℝ) (D μ n : ℕ)
    (hV : ∀ i, (V i).totalDegree ≤ D+1) (hp : p.totalDegree ≤ 2*D) (hn : n ≤ μ) :
    (test V p n).totalDegree ≤ 2*D + μ*(D+1) :=
  (test_degree V (D+1) hV p n).trans (Nat.add_le_add hp (Nat.mul_le_mul_right _ hn))

theorem test_eval (V : ι → MvPolynomial ι ℝ) (p : MvPolynomial ι ℝ) (w : ℝ → ι → ℝ)
    (U : Set ℝ) (ho : IsOpen U)
    (hw : ∀ t ∈ U, ∀ i, HasDerivAt (fun s => w s i) (eval (w t) (V i)) t) (n : ℕ) :
    ∀ t ∈ U, iteratedDeriv n (fun s => eval (w s) p) t = eval (w t) (test V p n) := by
  induction n with
  | zero => simp [test]
  | succ n ih =>
    intro t ht
    have he : iteratedDeriv n (fun s => eval (w s) p) =ᶠ[𝓝 t]
        (fun s => eval (w s) (test V p n)) :=
      Filter.eventually_of_mem (ho.mem_nhds ht) (fun s hs => ih s hs)
    rw [iteratedDeriv_succ]
    exact ((path_derivative V w t (hw t ht) _).congr_of_eventuallyEq he).deriv

/-- If a finite vanishing order is bounded by `μ`, these algebraic tests
suffice on the full connected time domain. -/
theorem zero_of_tests (V : ι → MvPolynomial ι ℝ) (p : MvPolynomial ι ℝ) (w : ℝ → ι → ℝ)
    (U : Set ℝ) (ho : IsOpen U) (hc : IsPreconnected U) (t₀ : ℝ) (ht₀ : t₀ ∈ U)
    (hw : ∀ t ∈ U, ∀ i, HasDerivAt (fun s => w s i) (eval (w t) (V i)) t)
    (ha : AnalyticOnNhd ℝ (fun t => eval (w t) p) U)
    (μ : ℕ) (horder : analyticOrderAt (fun t => eval (w t) p) t₀ ≠ ⊤ →
      analyticOrderAt (fun t => eval (w t) p) t₀ ≤ μ)
    (hz : ∀ n ≤ μ, eval (w t₀) (test V p n) = 0) : ∀ t ∈ U, eval (w t) p = 0 := by
  refine PathJet.zero_of_order_bound _ U hc t₀ ht₀ ha μ horder ?_
  intro n hn
  exact (test_eval V p w U ho hw n t₀ ht₀).trans (hz n hn)

end

end SharpLN.PathPolynomial
