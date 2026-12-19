module

public import PeriodStokes.Germs
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-!
# Checking identities on polynomial tangent constraints
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {m n : ℕ} {S : Set (RealSpace m)} {ω η : RealSpace m → Form n m ℂ} {ι : Type*}

/-- Algebraic equations, or any differentiable defining
functions, can certify the differential identities. The
locus need only lie in their joint zero set. -/
theorem Agrees.of_constraints (p : ι → RealSpace m → ℝ)
    (hd : ∀ i x, x ∈ S → DifferentiableAt ℝ (p i) x)
    (hz : ∀ i x, x ∈ S → p i x = 0)
    (h : ∀ x ∈ S, ∀ v : Fin n → RealSpace m,
      (∀ i j, fderiv ℝ (p i) x (v j) = 0) → ω x v = η x v) : Agrees S ω η := by
  intro g x hg hS
  have hx : g x ∈ S := mem_of_mem_nhds (s := g ⁻¹' S) hS
  apply h (g x) hx (columns (fderiv ℝ g x))
  intro i j
  have he : p i ∘ g =ᶠ[𝓝 x] fun _ => 0 := hS.mono (fun y hy => hz i (g y) hy)
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hd i _ hx) (hg.differentiableAt (by simp))] at hh
  have he' := DFunLike.congr_fun hh (frame n j)
  simpa [columns] using he'

theorem Agrees.of_polynomials (p : ι → MvPolynomial (Fin m) ℝ)
    (hz : ∀ i x, x ∈ S → MvPolynomial.eval x (p i) = 0)
    (h : ∀ x ∈ S, ∀ v : Fin n → RealSpace m,
      (∀ i j, fderiv ℝ (fun y => MvPolynomial.eval y (p i)) x (v j) = 0) →
      ω x v = η x v) : Agrees S ω η := by
  refine Agrees.of_constraints (fun i y => MvPolynomial.eval y (p i)) ?_ hz h
  intro i x _
  exact (AnalyticOnNhd.eval_mvPolynomial (p i) x (mem_univ _)).differentiableAt

end SharpPeriods.Stokes
