module

public import DulacOmin.FamiliesPolynomial
public import Hilbert16.Interior.LocusGraph

@[expose] public section

/-!
# Multiplicity stratification of the horizontal nullcline

At each zero of the first velocity component, a finite vertical jet
recognizes either a regular level or an entire invariant vertical line.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge

namespace DulacOmin.Returns

def powers : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => x^i
  | _+1, 0, _ => 0
  | n+1, i+1, x => (i+1:ℕ) * powers n i x

theorem deriv_powers (n i : ℕ) (x : ℝ) : HasDerivAt (powers n i) (powers (n+1) i x) x := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => exact hasDerivAt_const x 1
    | succ i => simpa [powers] using hasDerivAt_pow (i+1) x
  | succ n ih =>
    cases i with
    | zero => exact hasDerivAt_const x 0
    | succ i => exact (ih i).const_mul ((i+1:ℕ):ℝ)

theorem powers_vanish {n i : ℕ} (hi : i < n) (x : ℝ) : powers n i x = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [powers, ih (Nat.lt_of_succ_lt_succ hi), mul_zero]

theorem analytic_powers (n i : ℕ) (x : ℝ) : AnalyticAt ℝ (powers n i) x := by
  induction n generalizing i with
  | zero => exact analyticAt_id.fun_pow i
  | succ n ih =>
    cases i with
    | zero => exact analyticAt_const
    | succ i => exact analyticAt_const.mul (ih i)

variable {T : Set Atom} {d : ℕ}

theorem code_powers (n i : ℕ) : Code T univ (powers n i) := by
  induction n generalizing i with
  | zero =>
    change Code T univ (fun x : ℝ => x^i)
    induction i with
    | zero => simpa using Code.const (T := T) (U := (univ : Set ℝ)) (1:ℝ)
    | succ i ih => simpa only [pow_succ, id_eq] using ih.mul Code.var
  | succ n ih =>
    cases i with
    | zero => exact Code.const _
    | succ i => exact (Code.const _).mul (ih i)

def jet (n : ℕ) (p : Coeff d) (z : Plane) :=
  ∑ i, p i * z.1 ^ i.1.val * powers n i.2.val z.2

theorem analytic_jet (n : ℕ) (w : Coeff d × Plane) : AnalyticAt ℝ (Function.uncurry (jet n)) w :=
  Finset.analyticAt_fun_sum _ (fun i _ =>
    ((analyticAt_pi_iff.mp analyticAt_fst i).mul ((analyticAt_fst.comp analyticAt_snd).fun_pow _)).mul
      ((analytic_powers _ _ _).comp (analyticAt_snd.comp analyticAt_snd)))

theorem jet_definable (n : ℕ) : DefMap T univ (Function.uncurry (jet (d := d) n)) :=
  Definable.graph (fun w _ => analytic_jet n w) (Code.sum Finset.univ fun i _ =>
    ((Code.first.proj i).mul (Code.second.fst.map (code_powers 0 i.1.val))).mul
      (Code.second.snd.map (code_powers n i.2.val)))

theorem jet_deriv (n : ℕ) (p : Coeff d) (x y : ℝ) :
    HasDerivAt (fun t => jet n p (x,t)) (jet (n+1) p (x,y)) y :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (deriv_powers n i.2.val y).const_mul (p i * x^i.1.val))

theorem jet_slice (n : ℕ) (p : Coeff d) (x : Plane) : AnalyticAt ℝ (jet n p) x :=
  (analytic_jet n (p,x)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem jet_vertical (n : ℕ) (p : Coeff d) (z : Plane) :
    fderiv ℝ (jet n p) z (0,1) = jet (n+1) p z := by
  have hd := (jet_slice n p z).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)) rfl
  exact hd.unique (jet_deriv n p z.1 z.2)

theorem vertical_dichotomy (p : Coeff d) (z : Plane) (hz : val p z = 0) :
    (∀ y, val p (z.1,y) = 0) ∨ ∃ i : Fin d, jet i.val p z = 0 ∧ jet (i.val+1) p z ≠ 0 := by
  by_cases h : ∃ i : Fin d, jet i.val p z = 0 ∧ jet (i.val+1) p z ≠ 0
  · exact .inr h
  have hzero (i : ℕ) (hi : i ≤ d) : jet i p z = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      by_contra hn
      exact h ⟨⟨i, hi⟩, ih (by omega), hn⟩
  have hall (n : ℕ) (i : ℕ) (hi : i+n = d+1) : ∀ y, jet i p (z.1,y) = 0 := by
    induction n generalizing i with
    | zero =>
      intro y
      apply Finset.sum_eq_zero
      intro k _
      rw [powers_vanish (show k.2.val < i by omega), mul_zero]
    | succ n ih =>
      have hh := ih (i+1) (by omega)
      intro y
      exact (is_const_of_deriv_eq_zero (fun u => (jet_deriv i p z.1 u).differentiableAt)
        (fun u => (jet_deriv i p z.1 u).deriv.trans (hh u)) y z.2).trans (hzero i (by omega))
  exact .inl (hall (d+1) 0 (by omega))

end DulacOmin.Returns
