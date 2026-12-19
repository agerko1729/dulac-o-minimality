module

public import PeriodSphere.Direction
public import PeriodSphere.Branch

@[expose] public section

/-!
# Vertical Jacobian of the simultaneous affine cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

namespace System

variable {a n q : ℕ} (P : System a n q) (s : CSpace a) (x v : Point n q)

def jac := fderiv ℂ (P.system s) x

def slope (j : Fin q) := fderiv ℂ (fun y => P.denom s y j) (Y x)

theorem jac_first : P.jac s x v 0 = ∑ i, 2 * Y x i * Y v i := by
  have hh := (P.vertical s).differentiable (by simp) x
  have h (i : Fin (n+1)) : DifferentiableAt ℂ (fun z : Point n q => Y z i) x :=
    (hasFDerivAt_apply (Fin.castAdd q i) x).differentiableAt
  rw [jac,diff_component hh]
  simp only [system,Fin.cons_zero]
  rw [diff_sum (f := fun i z => Y z i ^ 2) (fun i => (h i).pow 2)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [diff_sq (h i)]
  simp only [Y,diff_coord]

theorem jac_other (j : Fin q) : P.jac s x v j.succ =
    Z x j ^ 2 * P.slope s x j (Y v) + P.denom s (Y x) j * (2 * Z x j * Z v j) := by
  have hh := (P.vertical s).differentiable (by simp) x
  have h : DifferentiableAt ℂ (fun z : Point n q => Z z j) x :=
    (hasFDerivAt_apply (Fin.natAdd (n+1) j) x).differentiableAt
  have hp := (P.vertical_denom s j).differentiable (by simp) (Y x)
  have hd : DifferentiableAt ℂ (fun z => P.denom s (Y z) j) x :=
    hp.comp x (yLinear n q).differentiableAt
  rw [jac,diff_component hh]
  simp only [system,Fin.cons_succ]
  rw [diff_mul (f := fun z => Z z j ^ 2) (h.pow 2) hd,diff_sq h,diff_label hp]
  simp only [Z,diff_coord,slope]

theorem equations {s : CSpace a} {x : Point n q} (h : P.system s x = 1) :
    (∑ i, Y x i ^ 2) = 1 ∧ ∀ j, Z x j ^ 2 * P.denom s (Y x) j = 1 := by
  exact ⟨by simpa [system] using congrFun h 0,fun j => by simpa [system] using congrFun h j.succ⟩

theorem nonzero {s : CSpace a} {x : Point n q} (h : P.system s x = 1) (j : Fin q) :
    P.denom s (Y x) j ≠ 0 ∧ Z x j ≠ 0 := by
  have he := (P.equations h).2 j
  constructor <;> intro hh <;> simp [hh] at he

end System
end SharpPeriods.Sphere
