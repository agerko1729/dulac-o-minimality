module

public import PeriodGeometry.CoordinateRing

@[expose] public section

/-!
# Evaluating a cleared rectangular gauge

The ring action represents the coefficients of the
pullback in logarithmic tangent directions. An algebraic
gauge then produces a rational affine model, with
polynomial left coefficients.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Exponential SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Coordinates

variable {n a j r l : ℕ} {A : Affine n a}
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ]
    (C : A.Coordinates k R)

def fraction (t u : R) : Fraction (n+a) := ⟨C.polynomial t,C.polynomial u⟩

theorem fraction_value (t u : R) (x : Space (n+a)) (hx : x ∈ A.part) :
    (C.fraction t u).value x = C.point x hx t / C.point x hx u := by
  simp only [fraction,Fraction.value,C.evaluation x hx]

theorem fraction_regular (t u : R) (x : Space (n+a)) (hx : x ∈ A.part) (hu : C.point x hx u ≠ 0) :
    (C.fraction t u).regular x := by
  change eval x (C.polynomial u) ≠ 0
  rwa [C.evaluation x hx]

def scalar (t : R) : Fraction (n+a) := ⟨C.polynomial t,1⟩

theorem scalar_value (t : R) (x : Space (n+a)) (hx : x ∈ A.part) :
    (C.scalar t).value x = C.point x hx t := by
  simp only [scalar,Fraction.value,C.evaluation x hx,map_one,div_one]

variable [IsDomain R] (D : Calculus (FractionRing R) (Fin n)) (hD : D.Regular R)

theorem log_fraction (h : C.Euler D hD) (x : Space (n+a)) (hx : x ∈ A.part) (i : Fin n)
    (t u : R) (hu : C.point x hx u ≠ 0) :
    C.point x hx u ^ 2 * A.logDeriv i (C.fraction t u).value x =
      C.point x hx (D.base hD i t * u - t * D.base hD i u) := by
  let f := (C.fraction t u).value
  let g := fun z => eval z (C.polynomial u)
  let q := fun z => eval z (C.polynomial t)
  have hf : DifferentiableAt ℂ f x := ((C.fraction t u).analytic (C.fraction_regular _ _ x hx hu)).differentiableAt
  have hg : DifferentiableAt ℂ g x := (eval_analytic _ _).differentiableAt
  have hn : g x ≠ 0 := C.fraction_regular t u x hx hu
  have he : (fun z => f z * g z) =ᶠ[𝓝 x] q :=
    (hg.continuousAt.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h
  have hd := congrArg (fun p : Space (n+a) →L[ℂ] ℂ => p (A.field i x)) (he.fderiv_eq (𝕜 := ℂ))
  rw [fderiv_fun_mul hf hg,_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul] at hd
  change f x * A.logDeriv i g x + g x * A.logDeriv i f x = A.logDeriv i q x at hd
  unfold f g q at hd
  rw [C.log_rule D hD h x hx,C.log_rule D hD h x hx,C.evaluation x hx,C.fraction_value _ _ x hx] at hd
  rw [map_sub,map_mul,map_mul]
  field_simp at hd
  linear_combination hd

variable (B : Ordinary j r)

/-- Numerators of the contracted pullback, over the same
coefficient ring. -/
structure PullData where
  map : Fin j → Fraction (n+a)
  regular : ∀ x ∈ A.good, ∀ i, (map i).regular x
  into : MapsTo (AlgebraicChart.point map) A.good B.base
  den : R
  nonzero : den ≠ 0
  valid : ∀ x (hx : x ∈ A.good), C.point x hx.1 den ≠ 0
  num : Fin n → Matrix (Fin r) (Fin r) R
  realizes : ∀ x (hx : x ∈ A.good) i t q,
    C.point x hx.1 (num i t q) = C.point x hx.1 den * A.action B map i x t q

namespace PullData

variable {C B D hD} (P : C.PullData B) (G : RingFrame (D.base hD) P.den P.num)

def row (i : Fin (r+G.extra)) (t : Fin r) : Fraction (n+a) :=
  C.fraction (G.rows i t) (P.den^(r-1))

def coefficient (j : Fin n) (i t : Fin (r+G.extra)) : Fraction (n+a) := C.scalar (G.left j i t)

def restrict (r l : ℕ) : Rect r (r+l) := fun i t => if i.castAdd l = t then 1 else 0

theorem restrict_apply (M : Rect (r+l) r) (i j : Fin r) :
    (restrict r l * M) i j = M (i.castAdd l) j := by simp [restrict,Matrix.mul_apply]

omit [IsDomain R] in
theorem denominator (x : Space (n+a)) (hx : x ∈ A.good) : C.point x hx.1 (P.den^(r-1)) ≠ 0 := by
  rw [map_pow]
  exact pow_ne_zero _ (P.valid _ hx)

theorem identity (x : Space (n+a)) (hx : x ∈ A.good) :
    restrict r G.extra * values (P.row G) x = 1 := by
  ext i j
  rw [restrict_apply]
  simp only [values,row,C.fraction_value _ _ x hx.1,G.identity,one_apply]
  by_cases h : i = j
  · rw [ite_eq_left h,ite_eq_left h,div_self (P.denominator x hx)]
  · simp [h]

theorem compatible (h : C.Euler D hD) (x : Space (n+a)) (hx : x ∈ A.good) (i : Fin n) :
    A.rowDerivative (P.row G) i x + values (P.row G) x * A.action B P.map i x =
      values (P.coefficient G i) x * values (P.row G) x := by
  let f := C.point x hx.1
  let c := f P.den
  let u := f (P.den^(r-1))
  let Q := values (P.row G) x
  let L := values (P.coefficient G i) x
  let T := A.action B P.map i x
  let H := A.rowDerivative (P.row G) i x
  have hc : c ≠ 0 := P.valid x hx
  have hu : u ≠ 0 := P.denominator x hx
  have hr (p q) : f (G.rows p q) = u * Q p q := by
    change f _ = u * (C.fraction _ _).value x
    rw [C.fraction_value _ _ x hx.1]
    exact (mul_div_cancel₀ _ hu).symm
  have hl (p q) : f (G.left i p q) = L p q := (C.scalar_value _ _ hx.1).symm
  have ht (p q) : f (P.num i p q) = c * T p q := P.realizes x hx i p q
  ext p q
  have hv : u^2 * H p q = f (D.base hD i (G.rows p q) * P.den^(r-1) - G.rows p q * D.base hD i (P.den^(r-1))) :=
    C.log_fraction D hD h x hx.1 i _ _ hu
  have hr' : f (∑ b, G.rows p b * P.num i b q) = u*c * (Q*T) p q := by
    rw [map_sum,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul,hr,ht]; ring
  have hl' : f (∑ b, G.left i p b * G.rows b q) = u * (L*Q) p q := by
    rw [map_sum,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul,hl,hr,mul_left_comm]
  have he := congrArg f (G.equation i p q)
  simp only [map_add,map_mul,← hv,hr',hl'] at he
  change H p q + (Q*T) p q = (L*Q) p q
  apply mul_left_cancel₀ (mul_ne_zero hc (pow_ne_zero 2 hu))
  change c * (u^2 * H p q) + u * (u*c * (Q*T) p q) = c*u * (u * (L*Q) p q) at he
  linear_combination he

def model (h : C.Euler D hD) : A.Model B (r+G.extra) where
  map := P.map
  rows := P.row G
  left := P.coefficient G
  recover := restrict r G.extra
  map_regular := P.regular
  into := P.into
  row_regular x hx _ _ := C.fraction_regular _ _ x hx.1 (P.denominator x hx)
  identity := P.identity G
  left_regular := by intros; simp [coefficient,scalar,Fraction.regular]
  compatible := P.compatible G h

theorem exists_model [IsNoetherianRing R] [IsIntegrallyClosed R] (h : C.Euler D hD)
    (hp : D.Places (rationalMatrix P.den P.num) hD) :
    ∃ l, ∃ M : A.Model B l, M.map = P.map := by
  obtain ⟨F⟩ := D.ring_frame hD P.num P.nonzero hp
  exact ⟨_,P.model F h,rfl⟩

end PullData

end SharpPeriods.AlgebraicChart.Affine.Coordinates