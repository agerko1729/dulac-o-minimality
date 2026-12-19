module

public import PeriodRoots.Polynomial

@[expose] public section

/-!
# Moving the variable and the polynomial simultaneously
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset MvPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x t : E} {u : ℂ}
  {P Q : E → CP 1} {a b : CP 1}

def Shifted (x t : E) (u : ℂ) (P : E → CP 1) (a : CP 1) : Prop :=
  Varies x t P (a - C u * pderiv 0 (P x))

theorem Shifted.mul (h : Shifted x t u P a) (g : Shifted x t u Q b) :
    Shifted x t u (fun y => P y * Q y) (a * Q x + b * P x) := by
  unfold Shifted at *
  rw [show a * Q x + b * P x - C u * pderiv 0 (P x * Q x) =
      (a - C u * pderiv 0 (P x)) * Q x + (b - C u * pderiv 0 (Q x)) * P x by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring]
  exact h.mul g

theorem Shifted.leading {g : E → ℂ} (h : DifferentiableAt ℝ g x) :
    Shifted x t u (fun y => C (g y)) (C (dot g x t)) := by
  unfold Shifted
  simpa only [smul_eq_C_mul,mul_one,pderiv_C,mul_zero,sub_zero] using
    Varies.scale x t (1 : CP 1) h

def root (z : ℂ) : CP 1 := X 0 - C z

theorem Shifted.factor {g : E → ℂ} (h : DifferentiableAt ℝ g x) :
    Shifted x t u (fun y => root (g y)) (C (u - dot g x t)) := by
  unfold Shifted root
  have hg := (Varies.constant x t (X 0 : CP 1)).add (Varies.scale x t (-1 : CP 1) h)
  simpa [smul_eq_C_mul,sub_eq_add_neg] using hg

variable {ι : Type} [DecidableEq ι]

theorem Shifted.product (s : Finset ι) {F : ι → E → CP 1} {d : ι → CP 1}
    (h : ∀ i ∈ s, Shifted x t u (F i) (d i)) :
    Shifted x t u (fun y => ∏ i ∈ s, F i y)
      (∑ i ∈ s, d i * ∏ j ∈ s.erase i, F j x) := by
  induction s using Finset.induction_on with
  | empty => simpa [Shifted] using Varies.constant x t (1 : CP 1)
  | @insert i s hi ih =>
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    have hh := (h i (mem_insert_self ..)).mul hs
    simp only [prod_insert hi,sum_insert hi,erase_insert hi]
    have he : (∑ j ∈ s, d j * ∏ k ∈ (insert i s).erase j, F k x) =
        (∑ j ∈ s, d j * ∏ k ∈ s.erase j, F k x) * F i x := by
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
        prod_insert (fun ht => hi (mem_of_mem_erase ht))]
      ring
    rw [he]
    exact hh

end SharpPeriods.Roots
