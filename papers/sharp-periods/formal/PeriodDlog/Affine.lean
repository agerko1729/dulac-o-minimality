module

public import PeriodDlog.Euler
public import PeriodDlog.Locus

@[expose] public section

/-!
# The identity coordinate chart and its logarithmic fields
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Horizontal

namespace Forms.Frame

variable {n p : ℕ} {A : Forms n p} (F : A.Frame)

theorem matrix_id (v : Space p) : AlgebraicChart.matrix X v = 1 := by
  ext i j
  change eval v (pderiv j (X i)) = _
  by_cases he : i = j
  · subst i; simp
  · simp [he]

def chart : Affine p 0 where
  eqs := X
  domain := F.domain
  isOpen := F.domain_open
  nonsingular v _ := by rw [matrix_id]; exact isUnit_one

theorem u (v : Space p) (i : Fin p) : F.chart.u v i = v i := by
  change eval v (X (i.castAdd 0)) = _
  rw [eval_X]; rfl

theorem part_eq : F.chart.part = F.domain := by
  ext v
  exact and_iff_left (fun i => Fin.elim0 i)

theorem good_eq : F.chart.good = F.good := by
  ext v
  simp only [Affine.good, part_eq, mem_ofPred_eq, u]
  rfl

theorem tangent (v : Space p) (k : Fin p) : F.chart.tangent k v = Pi.single k 1 := by
  change (AlgebraicChart.matrix X v)⁻¹ *ᵥ Pi.single (k.castAdd 0) 1 = _
  rw [matrix_id,inv_one,Matrix.one_mulVec]
  rfl

theorem field (v : Space p) (k : Fin p) : F.chart.field k v = v k • Pi.single k 1 := by
  rw [Affine.field, u, tangent]

theorem logDeriv (g : Space p → ℂ) (v : Space p) (k : Fin p) : F.chart.logDeriv k g v = delta v k g := by
  rw [Affine.logDeriv,field,map_smul,smul_eq_mul]
  rfl

end Forms.Frame

end SharpPeriods.Dlog
