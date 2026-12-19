module

public import PeriodDlog.Connection

@[expose] public section

/-!
# An explicit common denominator on the chart

The product of the residual polynomial units is nonvanishing
even at points of the compact source on coordinate hyperplanes.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Exponential

namespace Forms.Frame

variable {n p r : ℕ} {A : Forms n p} (F : A.Frame)

def common : CPoly p := ∏ i, F.unit i

def others (i : Fin p) : CPoly p := ∏ j ∈ univ.erase i, F.unit j

def numerator (k i : Fin p) :=
  C (indicator (F.rank i) k) * F.common + X k * pderiv k (F.unit i) * F.others i

theorem others_mul (i : Fin p) : F.others i * F.unit i = F.common :=
  prod_erase_mul _ _ (mem_univ i)

theorem common_ne {v : Space p} (h : v ∈ F.domain) : eval v F.common ≠ 0 := by
  rw [common,map_prod]
  exact prod_ne_zero_iff.mpr fun i _ => h i

theorem numerator_eval {v : Space p} (h : v ∈ F.domain) (k i : Fin p) :
    eval v (F.numerator k i) = eval v F.common * F.rate k i v := by
  have hn : eval v (F.unit i) ≠ 0 := h i
  rw [numerator,rate,← F.others_mul i]
  simp only [map_add,map_mul,eval_C]
  field_simp

variable (R : Fin p → Mat r)

def fraction (k : Fin p) (a b : Fin r) : Fraction p :=
  ⟨∑ i, (F.numerator k i - F.numerator k A.reference) * C (R i a b), F.common⟩

theorem fraction_eq {v : Space p} (hv : v ∈ F.domain) (k : Fin p) :
    values (F.fraction R k) v = F.extended R v k := by
  ext a b
  simp only [values,fraction,Fraction.value,map_sum,map_mul,map_sub,eval_C,
    numerator_eval F hv,extended,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, mul_assoc, mul_div_cancel_left₀ _ (F.common_ne hv)]

def identityRow (p r : ℕ) (a b : Fin r) : Fraction p := ⟨C ((1 : Mat r) a b),1⟩

theorem identity_value (v : Space p) : values (identityRow p r) v = 1 := by
  ext a b
  simp only [values,identityRow,Fraction.value,eval_C,map_one,div_one]

theorem identity_deriv (k : Fin p) (v : Space p) :
    F.chart.rowDerivative (identityRow p r) k v = 0 := by
  ext a b
  have he : (identityRow p r a b).value = fun _ => (1 : Mat r) a b :=
    funext fun x => congrArg (fun M : Mat r => M a b) (identity_value x)
  change F.chart.logDeriv k (identityRow p r a b).value v = 0
  rw [logDeriv,he,delta_const]

def model (h : Horizontal.Flat (A.left R) A.base) : F.chart.Model (A.ordinary R h) r where
  map := F.map
  rows := identityRow p r
  left := F.fraction R
  recover := 1
  map_regular _ hv i := F.map_regular (F.good_eq ▸ hv) i
  into := by rw [good_eq]; exact F.into
  row_regular _ _ _ _ := by simp [identityRow,Fraction.regular]
  identity v _ := by
    rw [one_mul]
    exact identity_value (p := p) (r := r) v
  left_regular _ hv _ _ _ := F.common_ne (F.part_eq ▸ hv)
  compatible v hv i := by
    have hv' : v ∈ F.good := F.good_eq ▸ hv
    have hi : values (m := p+0) (identityRow p r) v = 1 := identity_value (p := p) (r := r) v
    rw [identity_deriv, hi, zero_add, one_mul, mul_one]
    exact (F.action R v i h hv').trans (F.fraction_eq R hv'.1 i).symm

end Forms.Frame

end SharpPeriods.Dlog
