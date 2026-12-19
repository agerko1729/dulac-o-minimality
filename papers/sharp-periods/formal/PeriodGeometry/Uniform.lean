module

public import PeriodGeometry.Horizontal
public import PeriodGeometry.Normalize
import SharpLN.AnnularSlice

@[expose] public section

/-!
# Uniform cost independent of the choice of periods

Right multiplication by a constant invertible matrix changes
the right residues by conjugation while preserving the left
equation. Simultaneous normalization makes the cost independent
of the coefficients of the right residues.
-/

noncomputable section

set_option autoImplicit false

open Matrix SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

variable {n s l r m d B v q h a b F D : ℕ} {R : ℝ}

namespace LogSolution

variable (Y : LogSolution n s l r R) (U : (Mat r)ˣ)

def change : LogSolution n s l r R where
  axes := Y.axes
  left := Y.left
  residue i := conjugate U (Y.residue i)
  commute := conjugate.commute U Y.commute
  value w := Y.value w * (U : Mat r)
  analytic w hw i j := by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ (fun k _ => (Y.analytic w hw i k).mul analyticAt_const)
  eqn w hw j a b := by
    have hv (k : Fin r) : HasDerivAt (fun u => Y.value (Function.update w j u) a k)
        ((Y.left j (Cover.proj s w) * Y.value w) a k) (w j) := by
      rw [← Y.eqn w hw]
      exact (SharpLN.Annular.coordinate_diff (Y.analytic _ hw a k).differentiableAt j).hasDerivAt
    rw [← Matrix.mul_assoc]
    change deriv (fun u => ∑ k, Y.value (Function.update w j u) a k * U.val k b) (w j) =
      ∑ k, (Y.left j (Cover.proj s w) * Y.value w) a k * U.val k b
    exact (HasDerivAt.fun_sum fun k _ => (hv k).mul_const (U.val k b)).deriv
  continuation w hw w' he := by
    rw [Y.continuation w hw w' he, Matrix.mul_assoc, Matrix.mul_assoc,
      conjugate.flow_eq, conjugate.intertwine]

theorem change_recover (w : Space n) :
    (Y.change U).value w * (↑U⁻¹ : Mat r) = Y.value w := by
  change Y.value w * (U : Mat r) * (↑U⁻¹ : Mat r) = _
  rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

end LogSolution

/-- The left coefficients are among the entries of the holomorphic
system. No data about continuation are included. -/
structure LeftCoefficients (H : ComplexSystem n m s d B R)
    (A : Fin n → Space n → Mat l) where
  index : Fin n → Fin l → Fin l → Fin m
  eqn : ∀ z ∈ polydisc n R, ∀ j i k, A j z i k = H.value z (index j i k)

namespace LogSolution

variable (Y : LogSolution n s l r 16) (H : ComplexSystem n m s d B 16)

theorem normalized (hc : LeftCoefficients H Y.left) (hm : ∀ i, UnitSpectrum (Y.residue i)) :
    ∃ U : (Mat r)ˣ, Nonempty ((Y.change U).Coefficients H 1) ∧
      ∀ i, UnitSpectrum ((Y.change U).residue i) := by
  obtain ⟨U,hU⟩ := normalize Y.residue Y.commute hm
  exact ⟨U, ⟨⟨hc.index, hc.eqn, by simpa only [change, Nat.cast_one] using hU⟩⟩,
    fun i => conjugate.unitSpectrum U (hm i)⟩

theorem uniform_outputs (A : Angles n s q) (hc : LeftCoefficients H Y.left)
    (hm : ∀ i, UnitSpectrum (Y.residue i)) :
    ∃ C : LogChart (n+n) (length m l r s + length m l r s) s (level n m s l r d B 1) (s*r),
      (∀ j : Fin (v+(n+m)), C.Output (fun y x => A.parameters H.inner y x j) 2) ∧
      (∀ i j, C.Output (fun (_ : RealSpace v) x => Y.value (A.logPoint x) i j) (order l B r 1 s)) := by
  obtain ⟨U,⟨hU⟩,he⟩ := Y.normalized H hc hm
  obtain ⟨C,hp,hy⟩ := (Y.change U).outputs H A (v := v) hU he
  refine ⟨C,hp,fun i j => ?_⟩
  have h := LogChart.Output.sum Finset.univ fun k _ => (hy i k).scale ((↑U⁻¹ : Mat r) k j)
  refine h.congr fun y x _ => ?_
  have h' := congrArg (fun M : Rect l r => M i j) (Y.change_recover U (A.logPoint x))
  simpa only [Matrix.mul_apply, mul_comm] using h'

end LogSolution

namespace SectorTests

variable (P : SectorTests v n m l h a b) (A : Angles n s q)
  (Y : LogSolution n s l r 16) (H : ComplexSystem n m s d B 16)
  (c : Fin r → ℂ) (W : Set (RealSpace a))

private theorem pairing (T : Rect l r) (u : Fin l → ℂ) (c : Fin r → ℂ) :
    (∑ j, c j * ∑ k, u k * T k j) = u ⬝ᵥ (T *ᵥ c) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem horizontal_change (U : (Mat r)ˣ) :
    P.horizontal A (Y.change U) H ((↑U⁻¹ : Mat r) *ᵥ c) W = P.horizontal A Y H c W := by
  simp only [horizontal, pairing, mulVec_mulVec, LogSolution.change_recover]

theorem uniform_cost (hc : LeftCoefficients H Y.left) (hm : ∀ i, UnitSpectrum (Y.residue i))
    (hw : Psi a W F D) :
    Psi v (P.horizontal A Y H c W) (horizontalFormat n m s l r d B 1 F v)
      (horizontalDegree s l r B 1 b D) := by
  obtain ⟨U,⟨hU⟩,he⟩ := Y.normalized H hc hm
  rw [← P.horizontal_change A Y H c W U]
  exact P.horizontal_cost A (Y.change U) H _ W hU he hw

end SectorTests

end SharpPeriods.Boxes