module

public import PeriodGeometry.Iteration

@[expose] public section

/-!
# Coordinate derivatives of the matrix action

Keep the derivative entrywise so that holomorphy and the
differential equations do not depend on a choice of matrix norm.
-/

noncomputable section

set_option autoImplicit false

open Matrix Set Filter SharpLN.LN SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {x : Space n} {i j : Fin n}
  {A : Space n → Mat r} {X Y : Space n → Vector r}

def dv (j : Fin n) (X : Space n → Vector r) (x : Space n) (a : Fin r) :=
  direction j (fun y => X y a) x

def dm (j : Fin n) (A : Space n → Mat r) (x : Space n) : Mat r :=
  fun a b => direction j (fun y => A y a b) x

def Equation (U : Set (Space n)) (j : Fin n) (A : Space n → Mat r)
    (X : Space n → Vector r) : Prop :=
  ∀ x ∈ U, dv j X x = A x *ᵥ X x

theorem dv_congr (ho : IsOpen U) (h : EqOn X Y U) (hx : x ∈ U) :
    dv j X x = dv j Y x := by
  funext a
  apply direction_congr
  filter_upwards [ho.mem_nhds hx] with y hy
  exact congrFun (h hy) a

theorem HolVec.dv (h : HolVec X U) (j : Fin n) : HolVec (dv j X) U :=
  fun a x hx => direction_analytic (h a x hx) j

theorem HolVec.sub (hX : HolVec X U) (hY : HolVec Y U) : HolVec (fun x => X x - Y x) U :=
  fun a x hx => (hX a x hx).sub (hY a x hx)

theorem dv_swap (hX : HolVec X U) (hx : x ∈ U) :
    dv i (dv j X) x = dv j (dv i X) x :=
  funext fun a => direction_swap (hX a x hx) i j

theorem dv_add (hX : HolVec X U) (hY : HolVec Y U) (hx : x ∈ U) :
    dv j (fun y => X y + Y y) x = dv j X x + dv j Y x := by
  funext a
  exact direction_eq_of_slice ((hX a x hx).add (hY a x hx)).differentiableAt _
    ((slice_deriv (hX a x hx).differentiableAt j).add (slice_deriv (hY a x hx).differentiableAt j))

theorem dv_sub (hX : HolVec X U) (hY : HolVec Y U) (hx : x ∈ U) :
    dv j (fun y => X y - Y y) x = dv j X x - dv j Y x := by
  funext a
  exact direction_eq_of_slice ((hX a x hx).sub (hY a x hx)).differentiableAt _
    ((slice_deriv (hX a x hx).differentiableAt j).sub (slice_deriv (hY a x hx).differentiableAt j))

theorem dv_act (hA : HolMat A U) (hX : HolVec X U) (hx : x ∈ U) :
    dv j (fun y => A y *ᵥ X y) x = dm j A x *ᵥ X x + A x *ᵥ dv j X x := by
  funext a
  apply direction_eq_of_slice (hA.act hX a x hx).differentiableAt j
  simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun b _ => ?_
  have h := (slice_deriv (hA a b x hx).differentiableAt j).mul (slice_deriv (hX b x hx).differentiableAt j)
  rw [Function.update_eq_self] at h
  exact h

theorem Equation.sub (h : Equation U j A X) (h' : Equation U j A Y)
    (hX : HolVec X U) (hY : HolVec Y U) : Equation U j A (fun x => X x - Y x) := by
  intro x hx
  rw [dv_sub hX hY hx,h x hx,h' x hx,mulVec_sub]

theorem HolVec.reset (hX : HolVec X U) (hs : Stable j U) :
    HolVec (fun x => X (ray j x 0)) U :=
  fun a x hx => (hX a _ (hs.zero hx)).comp (f := fun y => ray j y 0) (ray_fixed j x 0)

theorem dv_reset (hX : HolVec X U) (hs : Stable j U) (hx : x ∈ U) :
    dv j (fun y => X (ray j y 0)) x = 0 := by
  funext a
  apply direction_eq_of_slice (hX.reset hs a x hx).differentiableAt j
  simp only [ray,zero_mul,Function.update_idem,Pi.zero_apply]
  exact hasDerivAt_const _ _

theorem dv_slice_congr (ho : IsOpen U) (hX : HolVec X U) (hY : HolVec Y U)
    (h : ∀ x ∈ U, x j = 0 → X x = Y x) (hn : i ≠ j)
    (hx : x ∈ U) (h0 : x j = 0) : dv i X x = dv i Y x := by
  have he : ∀ᶠ t in 𝓝 (x i), Function.update x i t ∈ U := by
    apply (hasDerivAt_update x i (x i)).continuousAt
    simpa only [Function.update_eq_self] using ho.mem_nhds hx
  funext a
  apply direction_eq_of_slice (hX a _ hx).differentiableAt i
  refine (slice_deriv (hY a _ hx).differentiableAt i).congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  exact congrFun (h _ ht (by rw [Function.update_of_ne hn.symm,h0])) a

end SharpPeriods.Horizontal