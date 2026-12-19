module

public import PeriodGeometry.LogarithmicCover
public import PeriodGeometry.AxisPlace

@[expose] public section

/-!
# Commuting derivations and flatness over a rational field

An identity of commutators extends from the coefficient
ring to its fraction field. Covariant derivatives commute
on all rational rows once they commute on a spanning
family. This gives a pullback rule for algebraic flatness.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix

namespace SharpPeriods.Lattice

variable {R K L ι : Type*} [CommRing R] [Field K] [Field L] [Algebra R K] {n m r : ℕ}

namespace Calculus

variable (D : Calculus K ι)

def Commutes : Prop := ∀ i j x, D.diff i (D.diff j x) = D.diff j (D.diff i x)

theorem commute_of_base [Nontrivial R] [IsFractionRing R K] (h : D.Regular R)
    (hc : ∀ i j x, D.base h i (D.base h j x) = D.base h j (D.base h i x)) : D.Commutes := by
  intro i j x
  let f := algebraMap R K
  have hr (a : R) : D.diff i (D.diff j (f a)) = D.diff j (D.diff i (f a)) := by
    unfold f
    simp only [← D.base_eq h,hc i j a]
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) x
  have hm := hr a
  rw [← he] at hm
  simp only [D.product,map_add] at hm
  have hn : f b ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero b.property)
  apply mul_right_cancel₀ hn
  linear_combination hm-x*hr b

variable (A : ι → Matrix (Fin r) (Fin r) K)

theorem field_smul (i : ι) (a : K) (x : Row K r) :
    D.row A i (a • x) = D.diff i a • x + a • D.row A i x := by
  have hd : D.vector i (a • x) = D.diff i a • x + a • D.vector i x := by
    funext k
    exact D.product i a (x k)
  change D.vector i (a • x) + (a • x) ᵥ* A i = D.diff i a • x + a • (D.vector i x + x ᵥ* A i)
  rw [hd,smul_vecMul,smul_add,add_assoc]

def CommutingRows := ∀ i j x, D.row A i (D.row A j x) = D.row A j (D.row A i x)

theorem commute_of_standards (h : D.Commutes)
    (hs : ∀ i j t, D.row A i (D.row A j (Pi.single t 1)) = D.row A j (D.row A i (Pi.single t 1))) :
    D.CommutingRows A := by
  intro i j x
  have hx : x ∈ Submodule.span K (standards K r) := by
    rw [span_standards]
    exact fun j => ⟨_,rfl⟩
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨a,rfl⟩ := hx; exact hs i j a
  | zero => simp
  | add x y _ _ ih ih' => rw [map_add,map_add,map_add,map_add,ih,ih']
  | smul a x _ ih =>
    simp only [D.field_smul,map_add,ih,h i j a]
    abel

def Flat : Prop := ∀ i j a b, D.diff i (A j a b) + (A j * A i) a b =
  D.diff j (A i a b) + (A i * A j) a b

theorem flat_commutes (h : D.Commutes) (hf : D.Flat A) : D.CommutingRows A := by
  apply D.commute_of_standards A h
  intro i j t
  rw [acts_standard,acts_standard]
  exact funext (hf i j t)

end Calculus

namespace PullAction

variable {D : Calculus K (Fin n)} {A : Fin n → Matrix (Fin r) (Fin r) K}
    {E : Calculus L (Fin m)} {B : Fin m → Matrix (Fin r) (Fin r) L}
    {f : K →+* L} (H : PullAction D A E B f)

theorem vector (i : Fin m) (x : Row K r) :
    E.row B i (f ∘ x) = ∑ j, H.speed i j • (f ∘ D.row A j x) := by
  funext b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,H.row]

theorem second (i j : Fin m) (x : Row K r) :
    E.row B i (E.row B j (f ∘ x)) =
      (∑ t, E.diff i (H.speed j t) • (f ∘ D.row A t x)) +
        ∑ t, ∑ q, (H.speed j t * H.speed i q) • (f ∘ D.row A q (D.row A t x)) := by
  simp only [H.vector,map_sum,E.field_smul,Finset.sum_add_distrib,Finset.smul_sum,mul_smul]

theorem commuting (hd : D.CommutingRows A) (he : E.Commutes)
    (h : ∀ i j t, E.diff i (H.speed j t) = E.diff j (H.speed i t)) : E.CommutingRows B := by
  apply E.commute_of_standards B he
  intro i j t
  have hv : (Pi.single t 1 : Row L r) = f ∘ (Pi.single t 1 : Row K r) := by
    funext b
    by_cases ht : t = b <;> simp [ht,eq_comm]
  rw [hv,H.second,H.second]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by rw [h]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm,hd]

end PullAction

end SharpPeriods.Lattice

end

/-!
## Flatness in the altered rational field

Analytic flatness on the principal open implies a
polynomial identity after clearing the square of the
denominator. The Euler derivations on each affine
chart commute by holomorphic differentiation. Pulling
back the polynomial identity gives commuting operators
on every rational row.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.HolomorphicGerm SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.HolomorphicGerm

variable {n : ℕ}

theorem partial_comm (i j : Fin n) (t : Hol n) :
    partialValue i (partialValue j t) = partialValue j (partialValue i t) := by
  rw [← germ_rep t,partial_germ,partial_germ,partial_germ,partial_germ]
  apply (germ_eq _ _).mpr
  exact (analytic t).eventually_analyticAt.mono fun _ h => direction_swap h i j

end SharpPeriods.HolomorphicGerm

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

theorem δ_product (i : Fin n) (x y : D.Ring) : D.δ i (x*y) = D.δ i x*y + x*D.δ i y :=
  D.calculus.base_product D.regular_ring ..

theorem commutes : D.calculus.Commutes := by
  apply D.calculus.commute_of_base D.regular_ring
  intro i j x
  change D.δ i (D.δ j x) = D.δ j (D.δ i x)
  by_cases h : i = j
  · subst j; rfl
  let v := fun i => D.marked i * D.num (D.ρ : ℂ)⁻¹
  let H := fun i => (D.params.diff (D.order i)).op
  have hd (i t) : D.δ i t = v i * H i t := D.derive i t
  have hc (i j) (he : i ≠ j) : D.δ i (v j) = 0 := by
    rw [show v j = _ * _ from rfl,δ_product,δ_marked,δ_num,ite_eq_right he,zero_mul,mul_zero,zero_add]
  have hj : H i (H j x) = H j (H i x) := Subtype.ext (partial_comm (D.order i) (D.order j) x.val)
  rw [hd j x,hd i x,D.δ_product i (v j),D.δ_product j (v i),hc _ _ h,hc _ _ (Ne.symm h),zero_mul,zero_mul,zero_add,zero_add,
    hd,hd,hj,mul_left_comm]

end SharpPeriods.AlgebraicChart.Affine.Disc

namespace SharpPeriods.Horizontal.Principal

variable {n r : ℕ} (P : CPoly n) (C : Ordinary.Numerators n r)

theorem ordinary_commutes : (ordinary (n := n)).Commutes := by
  apply Calculus.commute_of_base _ (RingDerivative.regular partialDerivative)
  intro i j x
  simp only [RingDerivative.base_eq]
  exact pderiv_comm i j x

def curvatureTerm (i j : Fin n) (a b : Fin r) :=
  pderiv i (C j a b) * P - C j a b * pderiv i P + ∑ t, C j a t * C i t b

theorem curvature {B : Ordinary n r} (h : B.OnPrincipal P C) (hp : P ≠ 0)
    (i j : Fin n) (a b : Fin r) : curvatureTerm P C i j a b = curvatureTerm P C j i a b := by
  apply mul_left_cancel₀ hp
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_mul]
  by_cases hn : eval x P = 0
  · rw [hn,zero_mul,zero_mul]
  have he (t q : Fin n) : eval x (curvatureTerm P C t q a b) / (eval x P)^2 =
      (dm t (B.left q) x + B.left q x * B.left t x) a b := by
    let f := fun y => eval y (C q a b)
    let g := fun y => eval y P
    have hf := (eval_analytic (C q a b) x).differentiableAt
    have hg := (eval_analytic P x).differentiableAt
    have hh : (fun z => B.left q z a b) =ᶠ[𝓝 x] f/g := by
      filter_upwards [hg.continuousAt.eventually_ne hn] with z hz
      exact h.eqn _ hz q a b
    have hd := (slice_deriv hf t).div (slice_deriv hg t) (by simpa only [Function.update_eq_self] using hn)
    have ht := direction_eq_of_slice ((eval_analytic (C q a b) x).div (eval_analytic P x) hn).differentiableAt t hd
    simp only [Function.update_eq_self,direction_eval] at ht
    have hm : dm t (B.left q) x a b = (eval x (pderiv t (C q a b)) * eval x P - eval x (C q a b) *
        eval x (pderiv t P)) / eval x P ^ 2 := (direction_congr hh t).trans ht
    simp only [curvatureTerm,map_add,map_sub,map_mul,map_sum,add_div,Finset.sum_div,Matrix.add_apply,
      Matrix.mul_apply,hm,h.eqn x hn,div_mul_div_comm,pow_two]
  have ht := B.flat x (h.into hn) i j
  have heq := (he i j).trans ((congrArg (fun M => M a b) ht).trans (he j i).symm)
  rw [(div_left_inj' (pow_ne_zero 2 hn)).mp heq]

theorem flat {B : Ordinary n r} (h : B.OnPrincipal P C) (hp : P ≠ 0) :
    ordinary.Flat (rationalMatrix P C) := by
  intro i j a b
  let f := algebraMap (CPoly n) (FunctionField n)
  have hn : f P ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hp
  have he (i j : Fin n) :
      ordinary.diff i (rationalMatrix P C j a b) + (rationalMatrix P C j * rationalMatrix P C i) a b =
        f (curvatureTerm P C i j a b) / f P^2 := by
    simp only [curvatureTerm,map_add,map_sub,map_mul,map_sum,Matrix.mul_apply,rationalMatrix]
    rw [ordinary.quotient _ _ _ hn]
    simp only [f,ordinary_map,add_div,Finset.sum_div,div_mul_div_comm,pow_two]
  rw [he,he,curvature P C h hp]

end SharpPeriods.Horizontal.Principal

namespace SharpPeriods.Alteration.Projective.Window

variable {n r : ℕ} {P : CPoly n} (W : Window P) (D : W.V.Disc) (C : Ordinary.Numerators n r)

theorem commuting {B : Ordinary n r} (h : B.OnPrincipal P C) (hp : P ≠ 0) :
    D.calculus.CommutingRows (W.action D C) := by
  apply (W.pulls D C).commuting
  · exact Principal.ordinary.flat_commutes _ Principal.ordinary_commutes (Principal.flat P C h hp)
  · exact D.commutes
  · exact fun i j t => D.commutes i j (W.π D t)

end SharpPeriods.Alteration.Projective.Window