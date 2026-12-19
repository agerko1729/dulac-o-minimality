module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Real zeros on the exponential graph

A sequence of real constant-coefficient first-order operators gives a
Chebyshev bound by Rolle's theorem. This controls polynomial tests on
`(x, exp x)` and on `(x, a/x, exp x)`. Roots are counted without multiplicity.
-/

@[expose] public section

noncomputable section

namespace SharpLN.ExpZeros

open Set

set_option autoImplicit false

/-- Successively apply the operators `D - b` in list order. The derivative
at each step must exist on all of the real line. -/
def Killed : List ℝ → (ℝ → ℝ) → Prop
  | [], f => ∀ x, f x = 0
  | b :: ks, f => ∃ g, (∀ x, HasDerivAt f (b * f x + g x) x) ∧ Killed ks g

/-- The integrating factor for one operator. -/
private theorem factor {b : ℝ} {f g : ℝ → ℝ}
    (hD : ∀ x, HasDerivAt f (b * f x + g x) x) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (-b * y) * f y)
      (Real.exp (-b * x) * g x) x := by
  convert (((hasDerivAt_id x).const_mul (-b)).exp).mul (hD x) using 1 <;>
    first | rfl | (simp only [id_eq, mul_one]; ring)

/-- A nonzero function killed by `n` real first-order factors has fewer
than `n` real zeros. A finiteness assertion guards the use of `ncard`. -/
theorem Killed.root_bound {ks : List ℝ} {f : ℝ → ℝ}
    (h : Killed ks f) (hn : ∃ x, f x ≠ 0) :
    {x | f x = 0}.Finite ∧ {x | f x = 0}.ncard < ks.length := by
  induction ks generalizing f with
  | nil =>
      obtain ⟨x, hx⟩ := hn
      exact (hx (h x)).elim
  | cons b ks ih =>
      obtain ⟨g, hD, hg⟩ := h
      let F := fun x => Real.exp (-b * x) * f x
      have hc : Differentiable ℝ F := fun x => (factor hD x).differentiableAt
      by_cases hz : ∀ x, g x = 0
      · have hh : ∀ x, deriv F x = 0 := by
          intro x
          rw [(factor hD x).deriv, hz x, mul_zero]
        obtain ⟨x, hx⟩ := hn
        have hne : F x ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hx
        have hempty : {y | f y = 0} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          apply hne
          rw [is_const_of_deriv_eq_zero hc hh x y]
          exact mul_eq_zero_of_right _ hy
        simp [hempty]
      · push Not at hz
        obtain ⟨hf, hh⟩ := ih hg hz
        have bound (s : Set ℝ) (hs : s ⊆ {x | f x = 0}) (hf' : s.Finite) :
            s.ncard < (b :: ks).length := by
          have hcard : hf'.toFinset.card ≤ hf.toFinset.card + 1 := by
            apply Finset.card_le_of_interleaved
            intro x hx y hy hxy _
            have hfx : f x = 0 := hs (hf'.mem_toFinset.mp hx)
            have hfy : f y = 0 := hs (hf'.mem_toFinset.mp hy)
            have he : F x = F y := by simp [F, hfx, hfy]
            obtain ⟨z, hm, hgz⟩ :=
              exists_hasDerivAt_eq_zero hxy hc.continuous.continuousOn he (fun z _ => factor hD z)
            have gz : g z = 0 := (mul_eq_zero.mp hgz).resolve_left (Real.exp_ne_zero _)
            exact ⟨z, hf.mem_toFinset.mpr gz, hm⟩
          rw [Set.ncard_eq_toFinset_card _ hf', List.length_cons]
          rw [Set.ncard_eq_toFinset_card _ hf] at hh
          omega
        have hf' : {x | f x = 0}.Finite := by
          by_contra hinf
          obtain ⟨s, hs, hfin, heq⟩ := Set.Infinite.exists_subset_ncard_eq hinf (b :: ks).length
          exact (bound s hs hfin).ne heq
        exact ⟨hf', bound _ Subset.rfl hf'⟩

variable {ks : List ℝ} {f g : ℝ → ℝ}

theorem killed_zero (ks : List ℝ) : Killed ks (fun _ => 0) := by
  induction ks with
  | nil => exact fun _ => rfl
  | cons b ks ih =>
      refine ⟨fun _ => 0, ?_, ih⟩
      intro x
      simpa using hasDerivAt_const x (0 : ℝ)

theorem Killed.add (hf : Killed ks f) (hg : Killed ks g) :
    Killed ks (fun x => f x + g x) := by
  induction ks generalizing f g with
  | nil => exact fun x => by simp [hf x, hg x]
  | cons b ks ih =>
      obtain ⟨u, hD, hu⟩ := hf
      obtain ⟨v, hE, hv⟩ := hg
      refine ⟨_, ?_, ih hu hv⟩
      intro x
      convert (hD x).add (hE x) using 1
      ring

theorem Killed.const_mul (hf : Killed ks f) (c : ℝ) :
    Killed ks (fun x => c * f x) := by
  induction ks generalizing f with
  | nil => exact fun x => by simp [hf x]
  | cons b ks ih =>
      obtain ⟨u, hD, hu⟩ := hf
      refine ⟨_, ?_, ih hu⟩
      intro x
      convert (hD x).const_mul c using 1
      ring

theorem killed_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ → ℝ)
    (hu : ∀ i ∈ s, Killed ks (u i)) : Killed ks (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using killed_zero ks
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hu i (by simp)).add (ih fun j hj => hu j (by simp [hj]))

/-- A monomial times an exponential with real rate `b`. -/
def term (b : ℝ) (j : ℕ) (x : ℝ) : ℝ := x ^ j * Real.exp (b * x)

private theorem deriv_term (b c : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (term b j) (c * term b j x +
      (j * term b (j - 1) x + (b - c) * term b j x)) x := by
  unfold term
  convert ((hasDerivAt_id x).pow j).mul (((hasDerivAt_id x).const_mul b).exp) using 1 <;>
    first | rfl | (simp only [id_eq, mul_one, Pi.pow_apply]; ring)

/-- Each factor with the right rate removes a power of `x`. Other
factors do not increase that power. There is no ordering requirement. -/
theorem killed_term (b : ℝ) (j : ℕ) (h : j < ks.count b) : Killed ks (term b j) := by
  induction ks generalizing j with
  | nil => simp at h
  | cons c ks ih =>
      refine ⟨fun x => j * term b (j - 1) x + (b - c) * term b j x, deriv_term b c j, ?_⟩
      apply Killed.add
      · by_cases hj : j = 0
        · simpa [hj] using killed_zero ks
        · have hle : (c :: ks).count b ≤ ks.count b + 1 := by
            by_cases he : c = b <;> simp [he]
          exact (ih (j - 1) (by omega)).const_mul j
      · by_cases he : c = b
        · simpa [he] using killed_zero ks
        · have hh : j < ks.count b := by simpa [he] using h
          exact (ih j hh).const_mul (b - c)

/-- Include `m` factors at each rate from zero through `n-1`. -/
def rates (m : ℕ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => List.replicate m (n : ℝ) ++ rates m n

@[simp] theorem length_rates (m n : ℕ) : (rates m n).length = n * m := by
  induction n with
  | zero => simp [rates]
  | succ n ih => simp [rates, ih, Nat.add_mul, Nat.add_comm]

theorem count_rates (m n i : ℕ) (hi : i < n) : m ≤ (rates m n).count (i : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [rates, List.count_append]
      by_cases he : i = n
      · simp [he]
      · have := ih (by omega)
        omega

private theorem index_le {ι : Type*} (P : MvPolynomial ι ℝ)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) (i : ι) : m i ≤ P.totalDegree :=
  (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (P.degreeOf_le_totalDegree i)

/-- A bivariate polynomial on the graph of unrestricted real exponentiation. -/
def evalExp (P : MvPolynomial (Fin 2) ℝ) (x : ℝ) : ℝ :=
  MvPolynomial.eval ![x, Real.exp x] P

theorem killed_evalExp (P : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    Killed (rates (d + 1) (d + 1)) (evalExp P) := by
  have he : evalExp P = fun x => ∑ m ∈ P.support, P.coeff m * term (m 1) (m 0) x := by
    funext x
    simp [evalExp, MvPolynomial.eval_eq', Fin.prod_univ_two, term, Real.exp_nat_mul]
  rw [he]
  apply killed_sum
  intro m hm
  have h₀ := (index_le P hm 0).trans hd
  have h₁ := (index_le P hm 1).trans hd
  have hc := count_rates (d + 1) (d + 1) (m 1) (by omega)
  exact (killed_term (m 1) (m 0) (by omega)).const_mul _

/-- On the entire real exponential graph, a degree-`d` polynomial either
vanishes identically or has strictly fewer than `(d+1)^2` distinct roots. -/
theorem exp_zero_bound (P : MvPolynomial (Fin 2) ℝ) {d : ℕ} (hd : P.totalDegree ≤ d) :
    (∀ x, evalExp P x = 0) ∨
    ({x | evalExp P x = 0}.Finite ∧ {x | evalExp P x = 0}.ncard < (d + 1)^2) := by
  by_cases h : ∀ x, evalExp P x = 0
  · exact .inl h
  push Not at h
  right
  simpa [pow_two] using (killed_evalExp P hd).root_bound h

/-- Test simultaneously on a reciprocal annular coordinate and on the
unrestricted exponential. The conclusion below excludes the pole. -/
def evalReciprocalExp (P : MvPolynomial (Fin 3) ℝ) (a x : ℝ) : ℝ :=
  MvPolynomial.eval ![x, a / x, Real.exp x] P

/-- Clear the reciprocal factor with `x^d` before differentiating. -/
def cleared (P : MvPolynomial (Fin 3) ℝ) (d : ℕ) (a x : ℝ) : ℝ :=
  ∑ m ∈ P.support, (P.coeff m * a ^ m 1) * term (m 2) (m 0 + (d - m 1)) x

theorem cleared_eq (P : MvPolynomial (Fin 3) ℝ) (a : ℝ) {x : ℝ} (hx : x ≠ 0)
    {d : ℕ} (hd : P.totalDegree ≤ d) :
    x ^ d * evalReciprocalExp P a x = cleared P d a x := by
  rw [evalReciprocalExp, MvPolynomial.eval_eq', Finset.mul_sum, cleared]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Fin.prod_univ_three]
  change x ^ d * (P.coeff m * (x ^ m 0 * (a / x) ^ m 1 * Real.exp x ^ m 2)) = _
  have hp : x ^ d = x ^ (d - m 1) * x ^ m 1 := by
    rw [← pow_add, Nat.sub_add_cancel ((index_le P hm 1).trans hd)]
  have he : x ^ m 1 * (a / x) ^ m 1 = a ^ m 1 := by
    rw [← mul_pow, mul_comm x, div_mul_cancel₀ a hx]
  rw [hp, term, pow_add, Real.exp_nat_mul, ← he]
  ring

theorem killed_cleared (P : MvPolynomial (Fin 3) ℝ) (a : ℝ) {d : ℕ}
    (hd : P.totalDegree ≤ d) : Killed (rates (2 * d + 1) (d + 1)) (cleared P d a) := by
  unfold cleared
  apply killed_sum
  intro m hm
  have h₀ := (index_le P hm 0).trans hd
  have h₂ := (index_le P hm 2).trans hd
  have hc := count_rates (2 * d + 1) (d + 1) (m 2) (by omega)
  exact (killed_term (m 2) (m 0 + (d - m 1)) (by omega)).const_mul _

/-- Degree-polynomial zero count away from the pole. For a positive annular
parameter `a`, one can take `s = Ioo a 1`. The bound is uniform in `a`,
the interval length in log coordinates and all coefficients. -/
theorem reciprocal_exp_zero_bound (P : MvPolynomial (Fin 3) ℝ) (a : ℝ)
    {d : ℕ} (hd : P.totalDegree ≤ d) (s : Set ℝ) (hs : 0 ∉ s) :
    (∀ x ∈ s, evalReciprocalExp P a x = 0) ∨
    ({x ∈ s | evalReciprocalExp P a x = 0}.Finite ∧
      {x ∈ s | evalReciprocalExp P a x = 0}.ncard < (d + 1) * (2 * d + 1)) := by
  have hn {x : ℝ} (hx : x ∈ s) : x ≠ 0 := fun he => hs (he ▸ hx)
  by_cases h : ∀ x ∈ s, evalReciprocalExp P a x = 0
  · exact .inl h
  push Not at h
  obtain ⟨x, hx, he⟩ := h
  have hne : cleared P d a x ≠ 0 := by
    rw [← cleared_eq P a (hn hx) hd]
    exact mul_ne_zero (pow_ne_zero _ (hn hx)) he
  have hsub : {y ∈ s | evalReciprocalExp P a y = 0} ⊆ {y | cleared P d a y = 0} := by
    rintro y ⟨hy, heq⟩
    change cleared P d a y = 0
    rw [← cleared_eq P a (hn hy) hd, heq, mul_zero]
  obtain ⟨hfin, hc⟩ := (killed_cleared P a hd).root_bound ⟨x, hne⟩
  rw [length_rates] at hc
  exact .inr ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans_lt hc⟩

end SharpLN.ExpZeros
