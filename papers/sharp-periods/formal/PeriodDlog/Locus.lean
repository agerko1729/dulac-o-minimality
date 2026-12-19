module

public import PeriodDlog.Forms

@[expose] public section

/-!
# Compact sources and rational projection
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Dlog

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Finset Matrix Set MvPolynomial SharpPeriods.AlgebraicChart

namespace Forms.Frame

variable {n p : ℕ} {A : Forms n p} (F : A.Frame)

def domain := {v : Space p | ∀ i, eval v (F.unit i) ≠ 0}

def compact := {v : Space p | (∀ i, ‖v i‖ ≤ 1) ∧ (∀ i, eval v (F.unit i) = 1)}

def good := {v : Space p | v ∈ F.domain ∧ ∀ i, v i ≠ 0}

theorem domain_open : IsOpen F.domain := by
  rw [domain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x => (eval_analytic _ x).continuousAt) continuous_const

theorem isCompact : IsCompact F.compact := by
  have he : F.compact = Metric.closedBall (0 : Space p) 1 ∩ ⋂ i, {v | eval v (F.unit i) = 1} := by
    ext v
    simp only [compact, mem_ofPred_eq, mem_inter_iff, Metric.mem_closedBall, mem_iInter,
      dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter fun _ =>
    isClosed_eq (continuous_iff_continuousAt.mpr fun x => (eval_analytic _ x).continuousAt) continuous_const)

theorem sub : F.compact ⊆ F.domain := fun _ hv i => by rw [hv.2 i]; exact one_ne_zero

theorem good_open : IsOpen F.good := by
  change IsOpen (F.domain ∩ {v : Space p | ∀ i, v i ≠ 0})
  rw [Set.ofPred_forall]
  exact F.domain_open.inter (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const)

variable {F} {v : Space p} (hv : v ∈ F.good)

include hv in
theorem measurement_ne (i : Fin p) : (A.linear *ᵥ F.full v) i ≠ 0 := by
  rw [factor]
  exact mul_ne_zero (suffix_ne v hv.2 _) (hv.1 i)

include hv in
theorem lead_ne : F.lead v ≠ 0 := by
  rw [lead, ← A.anchor (F.full v)]
  exact measurement_ne hv _

variable (F)

def map (i : Fin n) : Fraction p := ⟨F.coordinate i.castSucc, F.coordinate (Fin.last n)⟩

theorem point_apply (w : Space p) (i : Fin n) :
    point F.map w i = F.full w i.castSucc / F.lead w := by
  simp only [point, map, Fraction.value, coordinate_eval, lead]

theorem map_regular (h : v ∈ F.good) (i : Fin n) : (F.map i).regular v := by
  change eval _ (F.coordinate _) ≠ 0
  rw [coordinate_eval]
  exact lead_ne h

theorem homogeneous (h : v ∈ F.good) :
    Fin.snoc (point F.map v) 1 = (F.lead v)⁻¹ • F.full v := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; exact (inv_mul_cancel₀ (lead_ne h)).symm
  · rw [Fin.snoc_castSucc, point_apply, div_eq_inv_mul]; rfl

theorem projected (h : v ∈ F.good) (i : Fin p) :
    A.vector (point F.map v) i = (A.linear *ᵥ F.full v) i / F.lead v := by
  rw [vector, F.homogeneous h, Matrix.mulVec_smul, div_eq_inv_mul]; rfl

theorem into : MapsTo (point F.map) F.good A.base := by
  intro w hw i
  rw [F.projected hw]
  exact div_ne_zero (measurement_ne hw i) (lead_ne hw)

end Forms.Frame

end SharpPeriods.Dlog
