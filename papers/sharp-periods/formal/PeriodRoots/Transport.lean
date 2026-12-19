module

public import PeriodConnection.Integrals
public import SharpLN.LogNoetherian
public import PeriodGeometry.MatrixExp

@[expose] public section

/-!
# One-dimensional differentiation with a weighted lift

The field in the weighted equation need not vanish at the
origin. This allows a translation chosen separately for each
root to cancel the apparent double-pole term.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Connection MvPolynomial Set

variable {d q : ℕ}

def good (s : Coeffs 1 d q) := Transport.Boundary s ∧ ∃ T : Pivot 1 d q, s ∈ T.regular

theorem good_open : IsOpen {s : Coeffs 1 d q | good s} := by
  change IsOpen ({s | Transport.Boundary s} ∩ {s | ∃ T : Pivot 1 d q, s ∈ T.regular})
  rw [Set.ofPred_exists]
  exact Transport.boundary_open.inter (isOpen_iUnion fun T => T.open_regular)

open Classical in
def functional (s : Coeffs 1 d q) : Poly 1 →ₗ[ℝ] ℝ :=
  if h : ∃ L : Poly 1 →ₗ[ℝ] ℝ, ∀ p, L p = Transport.pmoment s p then h.choose else 0

theorem evaluated {s : Coeffs 1 d q} (hs : good s) (p : Poly 1) :
    functional s p = Transport.pmoment s p := by
  obtain ⟨hb,T,ht⟩ := hs
  have hu : ∃ L : Poly 1 →ₗ[ℝ] ℝ, ∀ p, L p = Transport.pmoment s p :=
    ⟨Transport.functional T.unit_fields ht hb, fun _ => rfl⟩
  rw [functional,dite_eq_left hu]
  exact hu.choose_spec _

theorem evaluated_near {s : Coeffs 1 d q} (hs : good s) (p : Poly 1) :
    (fun y => functional y p) =ᶠ[nhds s] (fun y => Transport.pmoment y p) :=
  Filter.mem_of_superset (good_open.mem_nhds hs) (fun _ h => evaluated h p)

theorem functional_diff {s : Coeffs 1 d q} (hs : good s) (p : Poly 1) :
    DifferentiableAt ℝ (fun y => functional y p) s := by
  obtain ⟨T,ht⟩ := hs.2
  exact (T.derivative ht hs.1 p).1.congr_of_eventuallyEq (evaluated_near hs p)

variable {s v : Coeffs 1 d q} (hs : good s) {p b : Poly 1} {c : Fin q → Poly 1}

include hs in
theorem derivative (he : ∀ i, p * poly v i + b * pderiv 0 (poly s i) = c i * poly s i) :
    fderiv ℝ (fun y => functional y p) s v =
      functional s (pderiv 0 b - C (1/2) * ∑ i, c i) := by
  obtain ⟨T, ht⟩ := hs.2
  have ha : ∀ i, ((-poly v) i).totalDegree ≤ cutoff 1 d q := by
    intro i
    rw [Pi.neg_apply,totalDegree_neg]
    exact (poly_degree v i).trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨w, _, hw⟩ := T.reaches s ht _ ha
  have hh := equations hw
  let a := field w
  let f := rate w
  have hv : Transport.Equations (poly s) 0 (fun j => b-p*a j) (fun i => c i-p*f i) := by
    intro i
    have hu := hh i
    simp only [Pi.zero_apply,zero_add,Fin.sum_univ_one] at hu ⊢
    linear_combination he i - p * hu
  have ht' := Transport.pmoment_vertical T.unit_fields ht hs.1 hv
  have hm : Transport.drift (fun j => b-p*a j) (fun i => c i-p*f i) =
      (pderiv 0 b - C (1/2) * ∑ i, c i) - Transport.operator a f p := by
    simp only [Transport.drift,Transport.operator,Fin.sum_univ_one,Finset.sum_sub_distrib,
      ← Finset.mul_sum,map_sub,Derivation.leibniz,smul_eq_mul]
    ring
  rw [hm,← evaluated hs,map_sub,sub_eq_zero] at ht'
  rw [(evaluated_near hs p).fderiv_eq,ht',evaluated hs]
  exact (Transport.pmoment_derivative T.open_regular T.unit_fields ht hs.1 p).2 v a f hh

end SharpPeriods.Roots
