module

public import PeriodSphere.Exterior
public import PeriodStokes.Germs

@[expose] public section

/-!
# Holomorphic top forms restricted to smooth complete intersections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Filter

variable {n m r k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : E →L[ℝ] CSpace m) {F : CSpace m → CSpace r} {g : RealSpace k → E}
  {x : RealSpace k} {b : CSpace r}

/-- A derivative of any smooth germ entering the level set is
in the complex kernel, even when the germ is only real smooth. -/
theorem tangent_level (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℂ F (D (g x)))
    (he : ∀ᶠ y in 𝓝 x, F (D (g y)) = b) (v : RealSpace k) :
    fderiv ℂ F (D (g x)) (D (fderiv ℝ g x v)) = 0 := by
  have hh := (hF.hasFDerivAt.restrictScalars ℝ).comp x (D.hasFDerivAt.comp x hg.hasFDerivAt)
  have hz : F ∘ D ∘ g =ᶠ[𝓝 x] fun _ => b := he
  have ht := (hh.congr_of_eventuallyEq hz.symm).unique (hasFDerivAt_const b x)
  exact DFunLike.congr_fun ht v

theorem level_dependent {u : Fin (n+1) → RealSpace k} (hg : DifferentiableAt ℝ g x)
    (hF : DifferentiableAt ℂ F (D (g x))) (hs : Function.Surjective (fderiv ℂ F (D (g x))))
    (he : ∀ᶠ y in 𝓝 x, F (D (g y)) = b) (hd : m ≤ n+r) :
    ¬ LinearIndependent ℂ (D ∘ fderiv ℝ g x ∘ u) :=
  tangent_dependent (fderiv ℂ F (D (g x))).toLinearMap hs hd (fun i => tangent_level D hg hF he (u i))

/-- Holomorphic forms of top degree are closed after restriction
to smooth complete intersections. -/
theorem top_closed {D : RealSpace k →L[ℝ] CSpace m} {A : CSpace m →L[ℂ] CSpace n}
    {S : Set (RealSpace k)} {c : CSpace m → ℂ} (hd : m ≤ n+r)
    (hc : ∀ x ∈ S, DifferentiableAt ℂ c (D x)) (hF : ∀ x ∈ S, DifferentiableAt ℂ F (D x))
    (hs : ∀ x ∈ S, Function.Surjective (fderiv ℂ F (D x))) (he : ∀ x ∈ S, F (D x) = b) :
    Stokes.Agrees S (extDeriv (form D c A)) 0 := by
  intro g x hg hS
  have hx := mem_of_mem_nhds (s := g ⁻¹' S) hS
  have hl := level_dependent D (u := frame (n+1)) (hg.differentiableAt (by simp)) (hF _ hx)
    (hs _ hx) (hS.mono (fun y hy => he _ hy)) hd
  exact exterior_zero D (hc _ hx) A (columns (fderiv ℝ g x)) hl
end SharpPeriods.Sphere
