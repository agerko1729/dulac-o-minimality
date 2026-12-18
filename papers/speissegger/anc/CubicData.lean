module
public import CubicQuestion
public import Mathlib.Tactic.Ring

/-! # Both perturbations in one coefficient space of total degree at most three -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Cubic
open Question CycleQuestion
open FamilyQuestion (Coeff)
set_option autoImplicit false

def mon (i j : Fin 4) : Coeff 3 := fun ij => if ij = (i,j) then 1 else 0

private def val (p : Coeff 3) (z : Plane) := homogeneous p (z,1)

private theorem val_mon (i j : Fin 4) (z : Plane) :
    val (mon i j) z = if i.val+j.val ≤ 3 then z.1^i.val * z.2^j.val else 0 := by
  simp [val,homogeneous,mon,ite_mul,terms]

private theorem val_add (p q : Coeff 3) (z : Plane) :
    val (p+q) z = val p z + val q z := by
  simp only [val,homogeneous,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem val_neg (p : Coeff 3) (z : Plane) : val (-p) z = -val p z := by
  simp [val,homogeneous]

private theorem val_zero (z : Plane) : val 0 z = 0 := by simp [val,homogeneous]

private theorem val_smul (p : Coeff 3) (r : ℝ) (z : Plane) :
    val (r • p) z = r * val p z := by
  simp only [val,homogeneous,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def beta (s : Bool) : ℝ := if s then 1 else 0

def A (s : Bool) : Coeff 3 :=
  mon 0 0 + mon 2 0 + mon 0 2 + (-2*beta s) • mon 0 1

def Ax (s : Bool) : Coeff 3 :=
  mon 1 0 + mon 3 0 + mon 1 2 + (-2*beta s) • mon 1 1

def Ay (s : Bool) : Coeff 3 :=
  mon 0 1 + mon 2 1 + mon 0 3 + (-2*beta s) • mon 0 2

def c₀ (s : Bool) : Data 3 := (-Ay s,Ax s)
def c₁ (s : Bool) : Data 3 := (0,-A s)
def c₂ (s : Bool) : Data 3 := (Ax s + (-beta s) • mon 0 1, Ay s + beta s • mon 1 0)
def c₃ (s : Bool) : Data 3 := (-A s,(-beta s) • mon 0 0)
def c₄ (s : Bool) : Data 3 := (beta s • mon 1 0,beta s • mon 0 1)
def c₅ (s : Bool) : Data 3 := ((-beta s) • mon 0 0,0)
def e (s : Bool) : Data 3 :=
  ((-beta s) • mon 0 1 + mon 1 0 + -mon 3 0 + -mon 1 2,
    beta s • mon 1 0 + mon 0 1 + -mon 2 1 + -mon 0 3)

def spiralCoeffs (s : Bool) (t : ℝ) : Data 3 :=
  c₀ s + t • c₁ s + t^2 • c₂ s + t^3 • c₃ s + t^4 • c₄ s + t^5 • c₅ s
def cycleCoeffs (s : Bool) (t : ℝ) : Data 3 := c₀ s + t • e s

set_option maxHeartbeats 2000000 in
theorem spiral_eq (s : Bool) (t : ℝ) :
    (fun z => plane 3 (spiralCoeffs s t,z)) = field s t := by
  funext z
  change (val (spiralCoeffs s t).1 z, val (spiralCoeffs s t).2 z) = field s t z
  apply Prod.ext <;> dsimp [spiralCoeffs,c₀,c₁,c₂,c₃,c₄,c₅,A,Ax,Ay,field,Boundary.velocity]
  all_goals
    simp only [val_add,val_neg,val_smul,val_zero,val_mon]
    cases s <;> norm_num [beta,factor,normSq] <;> ring

set_option maxHeartbeats 2000000 in
theorem cycle_eq (s : Bool) (t : ℝ) :
    (fun z => plane 3 (cycleCoeffs s t,z)) = perturbation s t := by
  funext z
  change (val (cycleCoeffs s t).1 z, val (cycleCoeffs s t).2 z) = perturbation s t z
  apply Prod.ext <;> dsimp [cycleCoeffs,c₀,e,Ax,Ay,perturbation]
  all_goals
    simp only [val_add,val_neg,val_smul,val_mon]
    cases s <;> norm_num [beta,factor,normSq] <;> ring

theorem coefficients_ne (s : Bool) {t : ℝ} (ht : 0 < t) :
    cycleCoeffs s t ≠ spiralCoeffs s 0 := by
  intro he
  have hh := congrArg (fun q => (plane 3 (q,(2,0))).1) he
  rw [congrFun (cycle_eq s t) (2,0),congrFun (spiral_eq s 0) (2,0)] at hh
  norm_num [perturbation,field,normSq,Boundary.velocity] at hh
  exact ht.ne' hh

end Speissegger.Cubic
