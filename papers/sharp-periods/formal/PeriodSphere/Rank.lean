module

public import PeriodSphere.Jacobian

@[expose] public section

/-!
# Full vertical rank and unique lifts of tangent vectors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

namespace System

variable {a n q : ℕ} (P : System a n q) {s : CSpace a} {x : Point n q}

/-- Solve the linearized equations for the cover coordinates.
The base displacement is arbitrary. -/
def shift (s : CSpace a) (x : Point n q) (y : CSpace (n+1)) (b : CSpace q) : Point n q :=
  Fin.append y (fun j => (b j - Z x j ^ 2 * P.slope s x j y) / (2 * Z x j * P.denom s (Y x) j))

@[simp] theorem shift_Y (y : CSpace (n+1)) (b : CSpace q) : Y (P.shift s x y b) = y := Y_append _ _

theorem shift_eq (h : P.system s x = 1) (y : CSpace (n+1)) (b : CSpace q) (j : Fin q) :
    P.jac s x (P.shift s x y b) j.succ = b j := by
  rw [jac_other,shift, Y_append,Z_append]
  obtain ⟨hd,hz⟩ := P.nonzero h j
  field_simp
  ring

theorem shift_unique (h : P.system s x = 1) (v : Point n q) :
    v = P.shift s x (Y v) (Fin.tail (P.jac s x v)) := by
  conv_lhs => rw [← recover v]
  unfold shift
  apply congrArg (Fin.append (Y v))
  funext j
  obtain ⟨hd,hz⟩ := P.nonzero h j
  simp only [Fin.tail,jac_other]
  field_simp
  ring

/-- The relative Jacobian criterion holds at every complex
point and for every parameter, including outside the branch. -/
theorem submersion (h : P.system s x = 1) : Function.Surjective (P.jac s x) := by
  intro b
  let y := fun i => b 0 * Y x i / 2
  refine ⟨P.shift s x y (Fin.tail b),funext (Fin.cases ?_ (fun j => P.shift_eq h y _ j))⟩
  rw [jac_first,shift_Y]
  calc
    ∑ i, 2 * Y x i * y i = b 0 * ∑ i, Y x i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold y
      ring
    _ = b 0 := by rw [(P.equations h).1,mul_one]

theorem tangent_lift (h : P.system s x = 1) {y : CSpace (n+1)} (hy : ∑ i, 2 * Y x i * y i = 0) :
    ∃! v : Point n q, Y v = y ∧ P.jac s x v = 0 := by
  refine ⟨P.shift s x y 0,⟨P.shift_Y _ _,?_⟩,fun v hv => ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => P.shift_eq h y _ j) i
    rw [jac_first,shift_Y]
    exact hy
  rw [P.shift_unique h v,hv.1,hv.2]
  rfl

end System
end SharpPeriods.Sphere
