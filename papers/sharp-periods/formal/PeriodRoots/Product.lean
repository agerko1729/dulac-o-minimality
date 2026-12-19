module

public import PeriodRoots.Polynomial

@[expose] public section

/-!
# The logarithmic derivative of a product of leading coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset SharpPeriods.Horizontal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E}
  {ι : Type} [Fintype ι] {G : E → ι → ℂ}

omit [Fintype ι] in
theorem product_diff (h : DifferentiableAt ℝ G x) (s : Finset ι) :
    DifferentiableAt ℝ (fun y => ∏ a ∈ s, G y a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (differentiableAt_pi.mp h i).mul ih

theorem log_product (h : DifferentiableAt ℝ G x) (hc : ∀ a, G x a ≠ 0) (s : Finset ι) :
    dot (fun y => ∏ a ∈ s, G y a) x t / (∏ a ∈ s, G x a) =
      ∑ a ∈ s, fderiv ℝ G x t a / G x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi,← ih,dot,
      fderiv_fun_mul (differentiableAt_pi.mp h i) (product_diff h s),
      _root_.add_apply,_root_.smul_apply,smul_eq_mul,dot_apply h]
    have hn : (∏ a ∈ s, G x a) ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hc j
    field_simp [hc i,hn]
    ring

variable {r q : ℕ}

def parameter (z : Space r) (c : Space q) : Space (r+1) := Fin.snoc z (∏ a, c a)

variable {Z : E → Space r} {C : E → Space q}

theorem parameter_diff (hz : DifferentiableAt ℝ Z x) (hc : DifferentiableAt ℝ C x) :
    DifferentiableAt ℝ (fun y => parameter (Z y) (C y)) x := by
  apply differentiableAt_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [parameter,Fin.snoc_last] using product_diff hc univ
  · simpa only [parameter,Fin.snoc_castSucc] using differentiableAt_pi.mp hz j

theorem parameter_init (hz : DifferentiableAt ℝ Z x) (hc : DifferentiableAt ℝ C x) :
    Fin.init (fderiv ℝ (fun y => parameter (Z y) (C y)) x t) = fderiv ℝ Z x t := by
  ext i
  rw [Fin.init,← dot_apply (parameter_diff hz hc),← dot_apply hz]
  simp only [parameter,Fin.snoc_castSucc]

theorem parameter_last (hz : DifferentiableAt ℝ Z x) (hc : DifferentiableAt ℝ C x)
    (h : ∀ a, C x a ≠ 0) :
    fderiv ℝ (fun y => parameter (Z y) (C y)) x t (Fin.last r) / parameter (Z x) (C x) (Fin.last r) =
      ∑ a, fderiv ℝ C x t a / C x a := by
  rw [← dot_apply (parameter_diff hz hc)]
  simp only [parameter,Fin.snoc_last]
  exact log_product hc h univ

end SharpPeriods.Roots
