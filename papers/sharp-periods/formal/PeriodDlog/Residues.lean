module

public import PeriodDlog.Fraction
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Self-adjoint constant matrices give real boundary spectra

On a coordinate divisor the coefficient matrix is a signed
sum of the original matrices. The Hermitian condition on
all of them suffices, with no commutation hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix MvPolynomial SharpPeriods.AlgebraicChart SharpPeriods.Exponential

variable {n p r : ℕ} {M : Mat r}

theorem real_eigen (h : M.IsHermitian) {b : ℂ} (hb : (endo M).HasEigenvalue b) : b.im = 0 := by
  have he := hb.mem_spectrum
  rw [endo,AlgEquiv.spectrum_eq,h.spectrum_eq_image_range] at he
  obtain ⟨a,_,rfl⟩ := he
  exact Complex.ofReal_im a

theorem star_indicator (i : ℕ) (k : Fin p) : star (indicator i k) = indicator i k := by
  unfold indicator
  split <;> simp

namespace Forms.Frame

variable {A : Forms n p} (F : A.Frame) (R : Fin p → Mat r)

theorem extended_hermitian (hr : ∀ i, (R i).IsHermitian) {v : Space p} {k : Fin p}
    (hv : v k = 0) : (F.extended R v k).IsHermitian := by
  unfold extended
  simp only [rate_zero F hv]
  change _ᴴ = _
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_sum,star_mul,star_sub,star_indicator]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (R i b a) = R i a b := congrArg (fun M : Mat r => M a b) (hr i)
  rw [h,mul_comm]

theorem real (hf : Horizontal.Flat (A.left R) A.base) (hr : ∀ i, (R i).IsHermitian) :
    (F.model R hf).RealResidues := by
  intro v hv k hk b hb
  rw [F.u] at hk
  have he := F.fraction_eq R (F.part_eq ▸ hv) k
  change (endo (values (F.fraction R k) v)).HasEigenvalue b at hb
  rw [he] at hb
  exact real_eigen (F.extended_hermitian R hr hk) hb

end Forms.Frame

end SharpPeriods.Dlog
