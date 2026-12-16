module

public import DulacOmin.FamiliesDefinable
public import Hilbert16.Connectors.Frame

@[expose] public section

/-!
# The full coefficient space

The ambient coefficient array of the Hilbert16 connector has exponents
between zero and d on each axis. It contains all fields of total
degree at most d, and every array gives a field of total degree at
most 2d. This harmless enlargement also admits all four orientations.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Connector Hilbert16.Interior.Bridge
namespace DulacOmin

variable {A : Type} {d : ℕ} {T : Set Atom}

def PolynomialFamily (d : ℕ) (V : A × Plane → Plane) : Prop :=
  ∀ a, ∃ q : Data d, (fun y => V (a, y)) = system q

def coefficientField (d : ℕ) (w : Data d × Plane) : Plane := system w.1 w.2

theorem polynomial_coefficientField (d : ℕ) : PolynomialFamily d (coefficientField d) :=
  fun a => ⟨a, rfl⟩

theorem analytic_coefficientField (d : ℕ) : AnalyticOnNhd ℝ (coefficientField d) univ :=
  fun _ _ => ((analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)).prod
    ((analytic_val _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))

theorem coefficientField_definable (d : ℕ) : DefMap T univ (coefficientField d) := by
  have hp {f : Coeff d × Plane → ℝ} (h : Code T univ f) (n : ℕ) :
      Code T univ (fun w => f w ^ n) := by
    induction n with
    | zero => simpa only [pow_zero] using (Code.const (T := T) (U := (univ : Set (Coeff d × Plane))) 1)
    | succ n ih => simpa only [pow_succ] using ih.mul h
  have hc : Code T univ (fun w : Coeff d × Plane => val w.1 w.2) :=
    Code.sum Finset.univ fun i _ =>
      ((Code.first.proj i).mul (hp Code.second.fst i.1.val)).mul (hp Code.second.snd i.2.val)
  exact Definable.graph (analytic_coefficientField d)
    (((Code.first.fst.pair Code.second).map hc).pair ((Code.first.snd.pair Code.second).map hc))

private def polynomial (p : Coeff d) : Poly :=
  ∑ i, MvPolynomial.C (p i) * MvPolynomial.X 0 ^ i.1.val * MvPolynomial.X 1 ^ i.2.val

private theorem polynomial_degree (p : Coeff d) : (polynomial p).totalDegree ≤ 2 * d := by
  unfold polynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have := i.1.isLt
  have := i.2.isLt
  omega

private theorem polynomial_eval (p : Coeff d) (z : Plane) : eval (polynomial p) z = val p z := by
  simp [polynomial, eval, val]

theorem PolynomialFamily.polys {V : A × Plane → Plane} (hp : PolynomialFamily d V) (a : A) :
    ∃ P Q : Poly, P.totalDegree ≤ 2 * d ∧ Q.totalDegree ≤ 2 * d ∧
      (fun y => V (a, y)) = field P Q := by
  obtain ⟨q, hq⟩ := hp a
  rw [hq]
  exact ⟨polynomial q.1, polynomial q.2, polynomial_degree _, polynomial_degree _,
    funext fun y => Prod.ext (polynomial_eval _ _).symm (polynomial_eval _ _).symm⟩

theorem PolynomialFamily.of_polys {V : A × Plane → Plane}
    (hp : ∀ a, ∃ P Q : Poly, P.totalDegree ≤ d ∧ Q.totalDegree ≤ d ∧
      (fun y => V (a, y)) = field P Q) : PolynomialFamily d V := by
  intro a
  obtain ⟨P, Q, hp, hq, he⟩ := hp a
  obtain ⟨q, h⟩ := polynomial_system hp hq
  exact ⟨q, he.trans h.symm⟩

theorem PolynomialFamily.analytic {V : A × Plane → Plane} (hp : PolynomialFamily d V) (a : A) :
    AnalyticOnNhd ℝ (fun y => V (a, y)) univ := by
  obtain ⟨P, Q, _, _, he⟩ := hp.polys a
  rw [he]
  exact analytic_field P Q

def swapField (V : A × Plane → Plane) (w : A × Plane) := (V (w.1, w.2.swap)).swap

theorem PolynomialFamily.swap {V : A × Plane → Plane} (hp : PolynomialFamily d V) :
    PolynomialFamily d (swapField V) := by
  intro a
  obtain ⟨q, hq⟩ := hp a
  refine ⟨orient (false, true) q, funext fun y => ?_⟩
  change (V (a, y.swap)).swap = _
  rw [show V (a, y.swap) = system q y.swap from congrFun hq _]
  exact (orient_field (false, true) q y.swap).symm

/-- The scale and its reciprocal are independent until the final projection. -/
def scaleField (V : A × Plane → Plane) (w : (A × ℝ × ℝ) × Plane) : Plane :=
  w.1.2.2 • V (w.1.1, w.1.2.1 • w.2)

private def scaleCoeff (p : Coeff d) (r s : ℝ) : Coeff d :=
  fun i => s * p i * r ^ i.1.val * r ^ i.2.val

private theorem val_scaleCoeff (p : Coeff d) (r s : ℝ) (y : Plane) :
    val (scaleCoeff p r s) y = s * val p (r • y) := by
  unfold val
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = s * (p i * (r * y.1) ^ i.1.val * (r * y.2) ^ i.2.val)
  rw [mul_pow, mul_pow]
  unfold scaleCoeff
  ring

theorem PolynomialFamily.scale {V : A × Plane → Plane} (hp : PolynomialFamily d V) :
    PolynomialFamily d (scaleField V) := by
  rintro ⟨a, r, s⟩
  obtain ⟨q, hq⟩ := hp a
  refine ⟨(scaleCoeff q.1 r s, scaleCoeff q.2 r s), funext fun y => ?_⟩
  change s • V (a, r • y) = _
  rw [show V (a, r • y) = system q (r • y) from congrFun hq _]
  exact Prod.ext (val_scaleCoeff _ _ _ _).symm (val_scaleCoeff _ _ _ _).symm

end DulacOmin
