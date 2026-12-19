module

public import PeriodGeometry.FrobeniusRule

@[expose] public section

/-!
# The chain rule for prime curvature

An ordinary derivative family acts by precomposition.
Postcomposition with the covariant derivative along
a curve has scalar commutators given by successive
derivatives of the coordinate velocities.
-/

noncomputable section

set_option autoImplicit false

open Finset Function

namespace SharpPeriods.Arithmetic.Chain

abbrev End (M : Type*) [AddCommGroup M] := Module.End ℤ M

variable {R M T ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def post (U : End M) : End (T → M) where
  toFun f x := U (f x)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' z f := funext fun x => map_smul U z (f x)

theorem post_pow (U : End M) (n : ℕ) : (post (T := T) U)^n = post (U^n) := by
  induction n with
  | zero => ext; rfl
  | succ n ih => rw [pow_succ,pow_succ,ih]; ext; rfl

def pre (a : R) (v : T → T) : End (T → M) where
  toFun f x := a • f (v x)
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' z f := funext fun x => smul_comm a z (f (v x))

theorem pre_pow (a : R) (v : T → T) (n : ℕ) :
    (pre (M := M) a v)^n = pre (a^n) (v^[n]) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; ext f x; exact (one_smul R (f x)).symm
  | succ n ih =>
    rw [pow_succ',pow_succ',ih]
    ext f x
    exact (mul_smul a (a^n) (f (v^[n] (v x)))).symm

theorem pre_comm (a b : R) {v w : T → T} (h : Function.Commute v w) :
    Commute (pre (M := M) a v) (pre b w) := by
  apply LinearMap.ext
  intro f
  funext x
  change a • b • f (w (v x)) = b • a • f (v (w x))
  rw [h x,smul_comm]

theorem end_zero {p : ℕ} (hz : (p:R) = 0) : (p : End M) = 0 := by
  ext x
  rw [Module.End.natCast_apply,← Nat.cast_smul_eq_nsmul R,hz,zero_smul]
  rfl

variable [Fintype ι] (U : End M) (D : R → R)
  (hu : ∀ (a : R) (x : M), U (a • x) = D a • x + a • U x)
  (d : ι → T → T) (hd : ∀ i j, Function.Commute (d i) (d j))
  (a : ι → R) (H : T → M)
  (hc : ∀ z, U (H z) = ∑ i, a i • H (d i z))
  {p : ℕ} (hp : p.Prime) (hz : (p:R) = 0)

def curve (p : ℕ) := U^p-U

include hu hd hc hp hz in
theorem prime (ha : ∀ i, D^[p-1] (a i) = a i) :
    post (curve U p) H = (∑ i, (pre (M := M) (a i) (d i))^p) H := by
  let y := fun j i => pre (M := M) (D^[i] (a j)) (d j)
  let S := ∑ i, y i 0
  let x := post U - S
  have hk : post U H = S H := by
    funext z
    simp only [S,LinearMap.sum_apply,Finset.sum_apply]
    exact hc z
  have hx : x H = 0 := sub_eq_zero.mpr hk
  have he : (x^p) H = 0 := by
    rw [← Nat.sub_add_cancel hp.pos,pow_succ,Module.End.mul_apply,hx,map_zero]
  have hh (i j k) : y i 0 * y j k = y j k * y i 0 := (pre_comm _ _ (hd i j)).eq
  have hy (j i) : x*y j i = y j i*x+y j (i+1) := by
    have hg : S*y j i = y j i*S := by simp only [S,sum_mul,mul_sum,hh _ j i]
    have ht : post U * y j i = y j i * post U + y j (i+1) := by
      ext f z
      change U (D^[i] (a j) • f (d j z)) = D^[i] (a j) • U (f (d j z)) + D^[i+1] (a j) • f (d j z)
      rw [hu,iterate_succ_apply',add_comm]
    unfold x
    rw [sub_mul,mul_sub,ht,hg,add_sub_right_comm]
  have ht := Perturbation.sum_formula hp (end_zero (M := T → M) hz) x y hy hh univ
  change (post U - S + S)^p = _ at ht
  have hq (i) : y i (p-1) = y i 0 := by simp only [y,ha,iterate_zero_apply]
  simp only [sub_add_cancel,post_pow,hq,sum_add_distrib] at ht
  change post (U^p) H - post U H = _
  rw [ht,LinearMap.add_apply,LinearMap.add_apply,he,zero_add,hk,add_sub_cancel_left]
  rfl

include hu hd hc hp hz in
theorem powers (ha : ∀ i, D^[p-1] (a i) = a i) (hb : ∀ i, D (a i ^ p) = 0) (k : ℕ) (z : T) :
    ((curve U p)^(p^k)) (H z) = ∑ i, (a i)^(p*p^k) • H ((d i)^[p*p^k] z) := by
  let V := post (T := T) (curve U p)
  let y := fun i => (pre (M := M) (a i) (d i))^p
  let W := ∑ i, y i
  have hv : V H = W H := prime U D hu d hd a H hc hp hz ha
  have hj (i) : Commute (post U) (y i) := by
    rw [show y i = _ from pre_pow _ _ _]
    apply LinearMap.ext
    intro f
    funext x
    change U ((a i)^p • f ((d i)^[p] x)) = (a i)^p • U (f ((d i)^[p] x))
    rw [hu,hb,zero_smul,zero_add]
  have hq (i) : V * y i = y i * V := by
    have hh : V = post (U^p) - post U := by ext; rfl
    rw [hh,← post_pow,sub_mul,mul_sub,((hj i).pow_left p).eq,(hj i).eq]
  have hw : Commute V W := by
    change V * W = W * V
    simp only [W,mul_sum,sum_mul,hq]
  have hm (l : ℕ) : (V^l) H = (W^l) H := by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [pow_succ',Module.End.mul_apply,ih,← Module.End.mul_apply,(hw.pow_right l).eq,
        Module.End.mul_apply,hv,← Module.End.mul_apply,← pow_succ]
  have he := congrFun (hm (p^k)) z
  have hs (i j) : Commute (y i) (y j) := (pre_comm _ _ (hd i j)).pow_pow p p
  rw [show V = post _ from rfl,post_pow,show W = ∑ i, y i from rfl,
    Perturbation.sum_prime_pow hp (end_zero (M := T → M) hz) _ hs univ k] at he
  simp only [LinearMap.sum_apply,Finset.sum_apply,y,← pow_mul,pre_pow,← iterate_mul] at he
  exact he

end SharpPeriods.Arithmetic.Chain