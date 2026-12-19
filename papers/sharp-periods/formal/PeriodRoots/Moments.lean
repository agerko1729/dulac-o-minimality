module

public import PeriodRoots.Complex
public import PeriodRoots.Transport
public import PeriodRoots.Vary

@[expose] public section

/-!
# Differentiation of complex moments along a real family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Connection MvPolynomial

variable {d q : ℕ}

def mu (s : Coeffs 1 d q) : CP 1 →ₗ[ℂ] ℂ := lift (functional s)

theorem mu_diff {s : Coeffs 1 d q} (hs : good s) (p : CP 1) :
    DifferentiableAt ℝ (fun y => mu y p) s := by
  exact Complex.equivRealProdCLM.symm.differentiableAt.comp s
    ((functional_diff hs (rp 1 p)).prodMk (functional_diff hs (ip 1 p)))

def remainder (b : CP 1) (c : Fin q → CP 1) := pderiv 0 b - C (1/2) * ∑ i, c i

variable {s v : Coeffs 1 d q} {p b : CP 1} {c : Fin q → CP 1}
variable (he : ∀ i, p * up 1 (poly v i) + b * up 1 (pderiv 0 (poly s i)) = c i * up 1 (poly s i))

include he in
theorem project_moment (hs : good s) (L : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun y => functional y (project 1 L p)) s v =
      functional s (project 1 L (remainder b c)) := by
  have eq (i : Fin q) := congrArg (project 1 L) (he i)
  simp only [map_add,project_right] at eq
  have hc : C (1/2 : ℂ) = up 1 (C (1/2 : ℝ)) := by simp [up]
  simp only [remainder,hc,map_sub (project 1 L),project_deriv,project_real,map_sum]
  exact derivative hs eq

include he in
theorem mu_derivative (hs : good s) :
    dot (fun y => mu y p) s v = mu s (remainder b c) := by
  let f := fun y : Coeffs 1 d q => mu y p
  have eq (L : ℂ →L[ℝ] ℝ) : L (dot f s v) = fderiv ℝ (L ∘ f) s v := by
    rw [fderiv_comp s L.differentiableAt (mu_diff hs p),L.fderiv]
    rfl
  exact Complex.ext ((eq Complex.reCLM).trans (project_moment he hs Complex.reCLM))
    ((eq Complex.imCLM).trans (project_moment he hs Complex.imCLM))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x t : E} {F : E → Coeffs 1 d q} {P : E → CP 1} {a : CP 1}

theorem vary_mu (hs : good (F x)) (hF : DifferentiableAt ℝ F x) (hP : Varies x t P a)
    (h : ∀ i, P x * up 1 (poly (fderiv ℝ F x t) i) + b * up 1 (pderiv 0 (poly (F x) i)) =
      c i * up 1 (poly (F x) i)) :
    DifferentiableAt ℝ (fun y => mu (F y) (P y)) x ∧
      dot (fun y => mu (F y) (P y)) x t = mu (F x) (a + remainder b c) := by
  obtain ⟨hd,hg⟩ := hP (fun y => mu (F y)) (fun p => (mu_diff hs p).comp x hF)
  refine ⟨hd,?_⟩
  rw [hg,map_add,← mu_derivative h hs]
  unfold dot
  rw [fderiv_fun_comp x (mu_diff hs (P x)) hF]
  rfl

end SharpPeriods.Roots
