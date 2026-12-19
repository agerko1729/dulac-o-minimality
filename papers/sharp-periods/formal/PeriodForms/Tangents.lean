module

public import PeriodForms.Germs
public import PeriodStokes.Tangent

@[expose] public section

/-!
# Tangent equations and pullbacks in arbitrary source dimension
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Filter

open scoped Topology

variable {k n m : ℕ} {S : Set (RealSpace m)} {ω η : Field n m}

def plane (v : Fin n → RealSpace k) : RealSpace n →L[ℝ] RealSpace k :=
  ((Pi.basisFun ℝ (Fin n)).constr ℝ v).toContinuousLinearMap

theorem plane_eq (v : Fin n → RealSpace k) (i : Fin n) : plane v (Cycles.frame n i) = v i :=
  (Pi.basisFun ℝ (Fin n)).constr_basis ℝ v i

theorem Same.of_agrees (h : Agrees S ω η) : Same S ω η := by
  intro l g x hx hy
  apply ContinuousAlternatingMap.ext
  intro v
  let f := fun z => x + plane v z
  have he : f 0 = x := by simp [f]
  have hf : ContDiff ℝ ⊤ f := contDiff_const.add (plane v).contDiff
  have hh := h (g ∘ f) 0 ((he.symm ▸ hx).comp 0 hf.contDiffAt)
    (hf.continuous.continuousAt.eventually (he.symm ▸ hy))
  have hd : fderiv ℝ f 0 = plane v := ((plane v).hasFDerivAt.const_add x).fderiv
  have hv : columns (fderiv ℝ (g ∘ f) 0) = fderiv ℝ g x ∘ v := by
    rw [fderiv_comp 0 (he.symm ▸ hx.differentiableAt (by simp)) (hf.differentiable (by simp) 0),hd,he]
    funext i
    change fderiv ℝ g x (plane v (Cycles.frame n i)) = _
    rw [plane_eq]
    rfl
  change ω (g x) (fderiv ℝ g x ∘ v) = η (g x) (fderiv ℝ g x ∘ v)
  simpa only [density,Function.comp_apply,he,hv] using hh

theorem same_iff_agrees : Same S ω η ↔ Agrees S ω η := ⟨Same.agrees,Same.of_agrees⟩

theorem Same.of_polynomials {ι : Type*} (p : ι → MvPolynomial (Fin m) ℝ)
    (hz : ∀ i x, x ∈ S → MvPolynomial.eval x (p i) = 0)
    (h : ∀ x ∈ S, ∀ v : Fin n → RealSpace m,
      (∀ i j, fderiv ℝ (fun y => MvPolynomial.eval y (p i)) x (v j) = 0) →
      ω x v = η x v) : Same S ω η :=
  Same.of_agrees (Agrees.of_polynomials p hz h)

end SharpPeriods.Forms
