module

public import PeriodGeometry.Uniform
public import PeriodGeometry.Turns

@[expose] public section

/-!
# Sector costs from ordinary monodromy matrices

It suffices to know the changes of branch after positive circuits
and that the eigenvalues lie on the unit circle. Full column rank
at one point also gives commutation if it is not already known
from the action of the fundamental group.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

open Cover

variable {n s l r m d B v q h a b F D : ℕ} {R : ℝ}

/-- A horizontal rectangular period matrix on logarithmic
coordinates with one positive continuation law per generator. -/
structure MonodromySolution (n s l r : ℕ) (R : ℝ) where
  axes : s ≤ n
  left : Fin n → Space n → Mat l
  monodromy : Fin s → Mat r
  value : Space n → Rect l r
  analytic : ∀ w ∈ domain n s R, ∀ a b, AnalyticAt ℂ (fun v => value v a b) w
  eqn : ∀ w ∈ domain n s R, ∀ j a b, deriv (fun u => value (Function.update w j u) a b) (w j) =
    (left j (proj s w) * value w) a b
  generator : ∀ w ∈ domain n s R, ∀ j, value (w+circuit axes j) = value w * monodromy j

namespace MonodromySolution

variable (Y : MonodromySolution n s l r R)

theorem commuting_of_rank {w : Space n} (hw : w ∈ domain n s R)
    (hr : Function.Injective (Y.value w).mulVec) : Commuting Y.monodromy := by
  have he (i j) : Y.value w * (Y.monodromy i * Y.monodromy j) =
      Y.value (w+circuit Y.axes i+circuit Y.axes j) := by
    rw [Y.generator _ ((circuit_mem _ _).mpr hw), Y.generator _ hw, Matrix.mul_assoc]
  intro i j
  have hh : Y.value w * (Y.monodromy i * Y.monodromy j) =
      Y.value w * (Y.monodromy j * Y.monodromy i) := by
    rw [he, he, add_right_comm]
  change Y.monodromy i * Y.monodromy j = Y.monodromy j * Y.monodromy i
  ext a b
  have h : Y.value w *ᵥ ((Y.monodromy i * Y.monodromy j) *ᵥ Pi.single b 1) =
      Y.value w *ᵥ ((Y.monodromy j * Y.monodromy i) *ᵥ Pi.single b 1) := by
    rw [mulVec_mulVec, mulVec_mulVec, hh]
  simpa only [mulVec_single_one, col_apply] using congrFun (hr h) a

theorem continuation {L : Fin s → Mat r} (hc : Commuting L)
    (he : ∀ j, NormedSpace.exp (turn • L j) = Y.monodromy j)
    {w z : Space n} (hw : w ∈ domain n s R) (hp : proj s z = proj s w) :
    Y.value z = Y.value w * flow Y.axes L (z-w) := by
  let f := fun w => Y.value w * flow Y.axes L (-w)
  have hi (w) (hw : w ∈ domain n s R) (j : Fin s) : f (w+circuit Y.axes j) = f w := by
    unfold f
    rw [Y.generator _ hw, ← he, ← flow_circuit Y.axes L, Matrix.mul_assoc, ← flow_add _ _ hc,
      show circuit Y.axes j + -(w+circuit Y.axes j) = -w by abel]
  have eq := invariant_of_circuits Y.axes f hi hw hp
  calc
    Y.value z = f z * flow Y.axes L z := by
      unfold f
      rw [Matrix.mul_assoc, ← flow_add _ _ hc, neg_add_cancel, flow_zero, Matrix.mul_one]
    _ = f w * flow Y.axes L z := by rw [eq]
    _ = _ := by
      unfold f
      rw [Matrix.mul_assoc, ← flow_add _ _ hc, sub_eq_neg_add]

theorem exists_log (hc : Commuting Y.monodromy) (he : ∀ i, CircleSpectrum (Y.monodromy i)) :
    ∃ Z : LogSolution n s l r R, Z.value = Y.value ∧ Z.left = Y.left ∧
      (∀ i, UnitSpectrum (Z.residue i)) ∧ ∀ i, NormedSpace.exp (turn • Z.residue i) = Y.monodromy i := by
  obtain ⟨L,hL,hs,hM⟩ := commuting_logs Y.monodromy hc he
  refine ⟨⟨Y.axes,Y.left,L,hL,Y.value,Y.analytic,Y.eqn,?_⟩,rfl,rfl,hs,hM⟩
  exact fun _ hw _ hp => Y.continuation hL hM hw hp

end MonodromySolution

namespace SectorTests

open MvPolynomial

variable (P : SectorTests v n m l h a b) (A : Angles n s q)
  (Y : MonodromySolution n s l r 16) (H : ComplexSystem n m s d B 16)
  (c : Fin r → ℂ) (W : Set (RealSpace a))

def continued : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox (n+n) s, (fun i => (eval (A.parameters H.inner y x) (P.test i)).re) ∈ W ∧
    ∀ i, eval (A.parameters H.inner y x) (P.left i) =
      ∑ j, c j * ∑ k, eval (A.parameters H.inner y x) (P.row i k) * Y.value (A.logPoint x) k j}

/-- The format and degree are independent of the entries of the
monodromy, the choice of basis, and the values of the solution. -/
theorem continued_cost (hc : LeftCoefficients H Y.left) (hm : Commuting Y.monodromy)
    (he : ∀ i, CircleSpectrum (Y.monodromy i)) (hw : Psi a W F D) :
    Psi v (P.continued A Y H c W) (horizontalFormat n m s l r d B 1 F v)
      (horizontalDegree s l r B 1 b D) := by
  obtain ⟨Z,hv,hl,hs,_⟩ := Y.exists_log hm he
  have hZ : LeftCoefficients H Z.left := by rwa [hl]
  simpa only [horizontal,continued,hv] using P.uniform_cost A Z H c W hZ hs hw

end SectorTests

end SharpPeriods.Boxes