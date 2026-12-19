module

public import PeriodGeometry.Model
public import PeriodGeometry.RingFrame

@[expose] public section

/-!
# Evaluation of logarithmic derivations at complex points

Take polynomial generators of the coordinate ring. The
derivations kill the coefficient ring and differentiate
the marked parameters by the Euler rules. Invertibility
of the Jacobian identifies their evaluated velocities
with the logarithmic tangent fields on the affine chart.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Exponential SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine

variable {n a : ℕ} (A : Affine n a)
    (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ]

structure Coordinates where
  coord : Fin (n+a) → R
  equations : Fin (n+a) → MvPolynomial (Fin (n+a)) k
  extend : ∀ i, MvPolynomial.map (algebraMap k ℂ) (equations i) = A.eqs i
  generate : Function.Surjective (aeval coord : MvPolynomial (Fin (n+a)) k →ₐ[k] R)
  point : ∀ x ∈ A.part, R →ₐ[k] ℂ
  coordinate : ∀ x hx i, point x hx (coord i) = x i

namespace Coordinates

variable {A k R} (C : A.Coordinates k R)

def polynomial (t : R) : CPoly (n+a) := MvPolynomial.map (algebraMap k ℂ) (C.generate t).choose

theorem evaluate_polynomial (x : Space (n+a)) (hx : x ∈ A.part) (p : MvPolynomial (Fin (n+a)) k) :
    eval x (MvPolynomial.map (algebraMap k ℂ) p) = C.point x hx (aeval C.coord p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,map_X,aeval_X,eval_X,hp,C.coordinate]

theorem evaluation (x : Space (n+a)) (hx : x ∈ A.part) (u : R) :
    eval x (C.polynomial u) = C.point x hx u := by
  rw [polynomial,C.evaluate_polynomial x hx,(C.generate u).choose_spec]

def parameter (i : Fin (n+a)) := aeval C.coord (C.equations i)

theorem eval_parameter (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin (n+a)) :
    C.point x hx (C.parameter i) = AlgebraicChart.evaluate A.eqs x i := by
  rw [parameter,← C.evaluate_polynomial x hx,C.extend]
  rfl

variable [IsDomain R] (D : Calculus (FractionRing R) (Fin n)) (hD : D.Regular R)

structure Euler : Prop where
  constant : ∀ i t, D.base hD i (algebraMap k R t) = 0
  marked : ∀ (i : Fin n) (j : Fin (n+a)),
    D.base hD i (C.parameter j) = if j = i.castAdd a then C.parameter j else 0

theorem base_add (i : Fin n) (x y : R) : D.base hD i (x+y) = D.base hD i x + D.base hD i y := by
  apply IsFractionRing.injective R (FractionRing R)
  simp only [map_add,D.base_eq]

def velocity (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin n) : Space (n+a) :=
  fun j => C.point x hx (D.base hD i (C.coord j))

theorem differential (h : C.Euler D hD) (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin n)
    (p : MvPolynomial (Fin (n+a)) k) :
    fderiv ℂ (fun y => eval y (MvPolynomial.map (algebraMap k ℂ) p)) x (C.velocity D hD x hx i) =
      C.point x hx (D.base hD i (aeval C.coord p)) := by
  let f := fun p : MvPolynomial (Fin (n+a)) k => fun y => eval y (MvPolynomial.map (algebraMap k ℂ) p)
  have hd (p) : DifferentiableAt ℂ (f p) x := (eval_analytic _ _).differentiableAt
  have hg (j : Fin (n+a)) : HasFDerivAt (fun y : Space (n+a) => y j)
      (ContinuousLinearMap.proj (R := ℂ) j) x :=
    (ContinuousLinearMap.proj (R := ℂ) j : Space (n+a) →L[ℂ] ℂ).hasFDerivAt
  induction p using MvPolynomial.induction_on with
  | C t => simp [h.constant]
  | add p q hp hq =>
    simp only [map_add,base_add]
    rw [fderiv_fun_add (hd p) (hd q),_root_.add_apply,hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,map_X,aeval_X,eval_X,D.base_product,map_add,C.coordinate]
    rw [fderiv_fun_mul (hd p) (hg j).differentiableAt,_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,(hg j).fderiv]
    unfold f
    rw [hp,C.evaluate_polynomial x hx]
    change _ * C.point x hx (D.base hD i (C.coord j)) + _ = _
    ring

theorem velocity_eq (h : C.Euler D hD) (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin n) :
    C.velocity D hD x hx i = A.field i x := by
  let M := matrix A.eqs x
  let v := C.velocity D hD x hx i
  have he : M *ᵥ v = A.u x i • (Pi.single (i.castAdd a) 1 : Space (n+a)) := by
    funext j
    have hm := C.differential D hD h x hx i (C.equations j)
    rw [C.extend,Horizontal.differential] at hm
    simp only [direction_eval] at hm
    change _ = C.point x hx (D.base hD i (C.parameter j)) at hm
    rw [h.marked] at hm
    have hv : (M *ᵥ v) j = ∑ t, v t * eval x (pderiv t (A.eqs j)) := by
      simp only [M,matrix,Matrix.map_apply,jacobian,mulVec,dotProduct,mul_comm]
    rw [hv,hm]
    by_cases e : j = i.castAdd a
    · subst j; simp [C.eval_parameter,u]
    · simp [e]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (A.nonsingular x hx.1)
  have hh := congrArg (fun y => M⁻¹ *ᵥ y) he
  rw [mulVec_mulVec,nonsing_inv_mul M hu,one_mulVec,mulVec_smul] at hh
  exact hh

theorem log_rule (h : C.Euler D hD) (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin n) (t : R) :
    A.logDeriv i (fun z => eval z (C.polynomial t)) x = C.point x hx (D.base hD i t) := by
  rw [logDeriv,← C.velocity_eq D hD h x hx,polynomial,C.differential D hD h x hx,(C.generate t).choose_spec]

end Coordinates

end SharpPeriods.AlgebraicChart.Affine