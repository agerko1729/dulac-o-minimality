module

public import PeriodGKZ.Euler
public import PeriodGKZ.Exchange

@[expose] public section

/-!
# The actual solution is killed by every GKZ relation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Set

variable {m d l : ℕ} (D : Sys m d l) (s : Finset (J m d l)) (h : Axis m l)
  (v : Space m d l → J m d l → ℝ) (x : Space m d l) (u : J m d l)

theorem euler_times : times (euler D s h) v x u =
    (∑ j, (↑(2*mult h j) : ℝ) * x j * times (D.num j) v x u) +
      (activeWeight s h u : ℝ) * eval x D.den * v x u := by
  simp only [times,Matrix.mulVec,dotProduct,evalM_apply,euler,Matrix.of_apply,map_add,
    map_sum,map_mul,eval_C,eval_X,apply_ite (eval x),map_zero,add_mul,ite_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,Finset.mul_sum]

variable {D s x} {U : Set (Space m d l)} {T : Pivot m d (l+2)}
  (hx : x ∈ localSet T) (hU : IsOpen U) (hy : x ∈ U)
  (hv : D.Solution U (cut s moments))

include hx hy hv in
theorem scaling_kills : times (euler D s h) (cut s moments) x = 0 := by
  funext i
  have he (j) : times (D.num j) (cut s moments) x i =
      eval x D.den * (mask s (dv j moments x)) i := by
    rw [times,← hv.ode x hy,dv_cut]
    rfl
  simp only [euler_times,he,mask,cut,activeWeight,Pi.zero_apply]
  by_cases hi : i ∈ s
  · simp only [hi,ite_true]
    calc
      _ = eval x D.den * ((∑ j, (↑(2*mult h j) : ℝ)*x j*dv j moments x i) +
          (weight h i : ℝ) * moments x i) := by
        rw [mul_add,mul_sum]
        simp only [mul_left_comm,mul_assoc]
      _ = 0 := by rw [euler_eq h hx,mul_zero]
  · simp [hi]

include hx in
theorem exchange_cut (a b : Fin (l+2)) (i j k t : Power m d) (he : i.val+j.val = k.val+t.val) :
    dv (atSlot a i) (dv (atSlot b j) (cut s moments)) x =
      dv (atSlot a k) (dv (atSlot b t) (cut s moments)) x := by
  funext u
  by_cases hu : u ∈ s
  · simp only [dv,cut,mask,hu,ite_true]
    exact exchange hx (representative u) a b i j k t he
  · simp [dv,cut,mask,hu,Transport.dir]

include hx hU hy hv in
theorem box_kills (a b : Fin (l+2)) (i j k t : Power m d) (he : i.val+j.val = k.val+t.val) :
    times (box D a b i j k t) (cut s moments) x = 0 := by
  have eq (i j : Slot m d l) := hv.cov_apply hU hy (hv.twice hU hy j)
    (B := D.num j) (fun z hz => (hv.ode z hz j).symm) i
  unfold times box
  rw [map_sub,Matrix.sub_mulVec]
  change times _ _ _ - times _ _ _ = _
  rw [eq,eq,exchange_cut hx a b i j k t he,sub_self]

end SharpPeriods.GKZ
