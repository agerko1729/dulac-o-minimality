module
public import SquareStatement

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

open FamilyQuestion (Coeff)
def m (i j : Fin 8) : Coeff 7 := fun k => if k = (i,j) then 1 else 0
def evaluate (p : Coeff 7) (z : Plane) := homogeneous p (z,1)
private theorem e_m (i j : Fin 8) (z : Plane) :
    evaluate (m i j) z = if i.val+j.val ≤ 7 then z.1^i.val * z.2^j.val else 0 := by
  simp [evaluate,homogeneous,m,ite_mul,terms]
private theorem e_add (p q : Coeff 7) (z : Plane) : evaluate (p+q) z = evaluate p z + evaluate q z := by
  simp only [evaluate,homogeneous,Pi.add_apply,add_mul,Finset.sum_add_distrib]
private theorem e_sub (p q : Coeff 7) (z : Plane) : evaluate (p-q) z = evaluate p z - evaluate q z := by
  simp only [evaluate,homogeneous,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
private theorem e_scale (p : Coeff 7) (r : ℝ) (z : Plane) : evaluate (r • p) z = r * evaluate p z := by
  simp only [evaluate,homogeneous,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def dx := m 0 1 - m 0 2 - (2:ℝ) • (m 1 1 - m 1 2)
def dy := m 1 0 - m 2 0 - (2:ℝ) • (m 1 1 - m 2 1)
def hdx := (m 1 2 - (2:ℝ) • m 1 3 + m 1 4) -
  (3:ℝ) • (m 2 2 - (2:ℝ) • m 2 3 + m 2 4) + (2:ℝ) • (m 3 2 - (2:ℝ) • m 3 3 + m 3 4)
def hdy := (m 2 1 - (2:ℝ) • m 3 1 + m 4 1) -
  (3:ℝ) • (m 2 2 - (2:ℝ) • m 3 2 + m 4 2) + (2:ℝ) • (m 2 3 - (2:ℝ) • m 3 3 + m 4 3)

def coeff (h : ℝ) : Data 7 :=
  (dy + h^2 • dx - h • hdx, (-1:ℝ) • dx + h^2 • dy - h • hdy)
def transCoeff (a : ℝ) : Data 7 :=
  (dy + (2*a) • (m 1 0 - (2:ℝ) • m 1 1) - (a+a^2) • (m 0 0 - (2:ℝ) • m 0 1),
   (-1:ℝ) • dx - (2*a) • (m 0 1 - m 0 2))

theorem coeff_zero : coeff 0 = transCoeff 0 := by simp [coeff,transCoeff]
theorem coeff_cont : Continuous coeff := by unfold coeff; fun_prop
theorem trans_cont : Continuous transCoeff := by unfold transCoeff; fun_prop

set_option maxHeartbeats 800000 in
theorem coeff_eq (h : ℝ) (z : Plane) : plane 7 (coeff h,z) = unfoldField h z := by
  change (evaluate (coeff h).1 z,evaluate (coeff h).2 z) = _
  apply Prod.ext <;>
    simp only [coeff,dx,dy,hdx,hdy,e_sub,e_add,e_scale,e_m] <;>
    norm_num [velocity,unfoldField,gradient,H,f] <;> ring

theorem trans_eq (a : ℝ) (z : Plane) : plane 7 (transCoeff a,z) = shifted a z := by
  change (evaluate (transCoeff a).1 z,evaluate (transCoeff a).2 z) = _
  apply Prod.ext <;>
    simp only [transCoeff,dx,dy,e_sub,e_add,e_scale,e_m] <;>
    norm_num [velocity,shifted,gradient,f] <;> ring

end Speissegger.Square
