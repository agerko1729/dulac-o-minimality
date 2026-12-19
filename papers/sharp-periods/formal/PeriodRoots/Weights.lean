module

public import PeriodRoots.Measures
public import PeriodRoots.Gaudin

@[expose] public section

/-!
# Pairing the two orientations of each edge

In a tangent direction the logarithmic coefficient is a
linear combination of the commuting Gaudin matrices and
a scalar multiple of the identity.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Roots

open scoped BigOperators

open SharpLN.LN SharpPeriods.Exponential Finset Matrix SharpPeriods.Horizontal

variable {r : ℕ}

def fraction (z v : Space r) (i j : Fin r) := (v i-v j) / (z i-z j)

theorem flip (z v : Space r) (i j : Fin r) : fraction z v j i = fraction z v i j := by
  unfold fraction
  rw [← neg_sub (v i),← neg_sub (z i),neg_div_neg_eq]

def kernel (z v : Space r) (i j : Fin r) := (v i / (z i-z j)) • edge i j

theorem edge_split (z v : Space r) (i j : Fin r) :
    fraction z v i j • edge i j = kernel z v i j + kernel z v j i := by
  rw [kernel,kernel,edge_swap i j,← add_smul,fraction,← neg_sub (z i),div_neg,sub_div,sub_eq_add_neg]

theorem symmetric_sum {E : Type*} [AddCommMonoid E] (g : Fin r → Fin r → E) :
    (∑ i, ∑ j, (g i j + g j i)) = (∑ i, ∑ j, g i j) + (∑ i, ∑ j, g i j) := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => g j i)]

def motion (z v : Space r) : Mat r := ∑ i, ∑ j, fraction z v i j • edge i j

theorem motion_eq (z v : Space r) :
    motion z v = (2 : ℂ) • ∑ i, v i • gaudin z i := by
  unfold motion
  simp only [edge_split,symmetric_sum,two_smul]
  unfold kernel gaudin
  simp only [Finset.smul_sum,smul_smul,div_eq_mul_inv]

variable (z v : Space (r+1))

def left (r : ℕ) := (forms r).left (residues r)

def differential := combine (fun i => left r i z) v

def scalar := (v (Fin.last r) / z (Fin.last r)) * (-1/2 : ℂ)

theorem action_eq : differential z v =
    (1/4 : ℂ) • motion (Fin.init z) (Fin.init v) + scalar z v • (1 : Mat r) := by
  rw [differential,left,Dlog.Forms.combine_eq,test_sum]
  simp only [spair,vpair,rpair,shead,vhead,rhead,rref,smul_zero,add_zero,smul_smul,scalar,
    motion,Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [edge_self]
  · simp only [slot, ite_eq_right h, fraction, Fin.init, mul_comm]

theorem gaudin_eq : differential z v =
    (1/2 : ℂ) • (∑ i, v i.castSucc • gaudin (Fin.init z) i) + scalar z v • (1 : Mat r) := by
  rw [action_eq,motion_eq,smul_smul,show (1/4 : ℂ)*2 = 1/2 by norm_num]
  rfl

end SharpPeriods.Roots
