module

public import PeriodSphere.Form

@[expose] public section

/-!
# Pullback of the squared coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter

variable {n q : ℕ} {g : RealSpace n → Ambient n q} {x : RealSpace n}

def square (j : Fin n) (u : Point n q) := Y u j.succ ^ 2

theorem square_derivative (j : Fin n) (u v : Point n q) :
    fderiv ℂ (square j) u v = 2 * Y u j.succ * Y v j.succ := by
  have h : DifferentiableAt ℂ (fun u : Point n q => Y u j.succ) u :=
    (hasFDerivAt_apply (Fin.castAdd q j.succ) u).differentiableAt
  unfold square
  rw [diff_sq h]
  simp only [Y,diff_coord]

theorem square_pull (hg : DifferentiableAt ℝ g x) (j : Fin n)
    (he : ∀ᶠ y in 𝓝 x, square j (read (g y)) = (y j : ℂ)) (v : RealSpace n) :
    2 * Y (read (g x)) j.succ * Y (read (fderiv ℝ g x v)) j.succ = (v j : ℂ) := by
  have h : DifferentiableAt ℂ (square j) (read (g x)) :=
    (hasFDerivAt_apply (Fin.castAdd q j.succ) _).differentiableAt.pow 2
  let D := decode (arity n q)
  let L : RealSpace n →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have hh := (h.hasFDerivAt.restrictScalars ℝ).comp x (D.hasFDerivAt.comp x hg.hasFDerivAt)
  have ht : L =ᶠ[𝓝 x] square j ∘ D ∘ g := he.mono (fun _ hy => hy.symm)
  have hd := DFunLike.congr_fun ((hh.congr_of_eventuallyEq ht).unique L.hasFDerivAt) v
  rw [← square_derivative]
  exact hd

/-- The singular parametrizations need only be differentiable
at the point where the density is computed. -/
theorem System.density_eq {a : ℕ} (P : System a n q) (s : Space a) (hg : DifferentiableAt ℝ g x)
    (he : ∀ j, ∀ᶠ y in 𝓝 x, square j (read (g y)) = (y j : ℂ)) :
    density g (P.omega s) x = P.weight (read s) (read (g x)) := by
  have hm : Matrix.of (fun i j : Fin n => 2 * Y (read (g x)) j.succ *
      Y (read (columns (fderiv ℝ g x) i)) j.succ) = 1 := by
    ext i j
    change 2 * _ * Y (read (fderiv ℝ g x (frame n i))) j.succ = _
    rw [square_pull hg j (he j)]
    simp [frame,Pi.single_apply,Matrix.one_apply,eq_comm,apply_ite]
  rw [density,P.omega_apply,hm,Matrix.det_one,mul_one]
end SharpPeriods.Sphere
