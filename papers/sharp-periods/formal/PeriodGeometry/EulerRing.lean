module

public import PeriodGeometry.CoordinateRing
public import PeriodGeometry.FractionDerivation

@[expose] public section

/-!
# Constructing logarithmic derivations from the auxiliary equations

Invert the square Jacobian in the coordinate ring. The
resulting polynomial derivations kill the auxiliary
relations. It suffices that these generate the kernel
after localization at its generic point.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine.Coordinates

variable {n a : ℕ} {A : Affine n a}
    {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ]
    (C : A.Coordinates k R)

local notation "P" => MvPolynomial (Fin (n+a)) k

def jac : Matrix (Fin (n+a)) (Fin (n+a)) R :=
  fun i j => aeval C.coord (pderiv j (C.equations i))

def auxiliary (i : Fin a) := C.equations (i.natAdd n)

structure Etale : Prop where
  unit : IsUnit C.jac
  relations : ∀ i, aeval C.coord (C.auxiliary i) = 0
  kernel : ∀ p : P, aeval C.coord p = 0 →
    ∃ t : P, aeval C.coord t ≠ 0 ∧ t*p ∈ Ideal.span (range C.auxiliary)

def speed (i : Fin n) :=
  C.jac⁻¹ *ᵥ Pi.single (i.castAdd a) (C.parameter (i.castAdd a))

def partialValue (i : Fin n) (p : P) := ∑ j, aeval C.coord (pderiv j p) * C.speed i j

theorem partial_zero (i : Fin n) : C.partialValue i 0 = 0 := by simp [partialValue]

theorem partial_add (i : Fin n) (p q : P) : C.partialValue i (p+q) = C.partialValue i p + C.partialValue i q := by
  simp only [partialValue,map_add,add_mul,Finset.sum_add_distrib]

theorem partial_sub (i : Fin n) (p q : P) : C.partialValue i (p-q) = C.partialValue i p - C.partialValue i q := by
  simp only [partialValue,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem partial_mul (i : Fin n) (p q : P) :
    C.partialValue i (p*q) = C.partialValue i p * aeval C.coord q + aeval C.coord p * C.partialValue i q := by
  simp only [partialValue,pderiv_mul,map_add,map_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem partial_parameter (h : C.Etale) (i : Fin n) (j : Fin (n+a)) :
    C.partialValue i (C.equations j) = if j = i.castAdd a then C.parameter j else 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.unit
  change (C.jac *ᵥ C.speed i) j = _
  rw [speed,mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec,Pi.single_apply]
  split <;> simp_all

def vanishing (i : Fin n) : Ideal P where
  carrier := {p | aeval C.coord p = 0 ∧ C.partialValue i p = 0}
  zero_mem' := ⟨map_zero _,C.partial_zero _⟩
  add_mem' := by
    rintro p q ⟨hp,hp'⟩ ⟨hq,hq'⟩
    exact ⟨by rw [map_add,hp,hq,add_zero],by rw [partial_add,hp',hq',add_zero]⟩
  smul_mem' := by
    rintro p q ⟨hq,hq'⟩
    change aeval C.coord (p*q) = 0 ∧ C.partialValue i (p*q) = 0
    exact ⟨by rw [map_mul,hq,mul_zero],by rw [partial_mul,hq,hq',mul_zero,mul_zero,add_zero]⟩

theorem partial_relations (h : C.Etale) (i : Fin n) : Ideal.span (range C.auxiliary) ≤ C.vanishing i := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  refine ⟨h.relations _,?_⟩
  have hn : j.natAdd n ≠ i.castAdd a := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_natAdd,Fin.val_castAdd] at hh
    omega
  rw [auxiliary,C.partial_parameter h,ite_eq_right hn]

variable [IsDomain R]

theorem partial_kernel (h : C.Etale) (i : Fin n) {p : P} (hp : aeval C.coord p = 0) :
    C.partialValue i p = 0 := by
  obtain ⟨t,ht,he⟩ := h.kernel p hp
  have hh := (C.partial_relations h i he).2
  rw [partial_mul,hp,mul_zero,zero_add,mul_eq_zero] at hh
  exact hh.resolve_left ht

def derivative (i : Fin n) (x : R) := C.partialValue i (C.generate x).choose

theorem derivative_aeval (h : C.Etale) (i : Fin n) (p : P) :
    C.derivative i (aeval C.coord p) = C.partialValue i p := by
  let t := (C.generate (aeval C.coord p)).choose
  have he : aeval C.coord (t-p) = 0 := by
    rw [map_sub,show aeval C.coord t = aeval C.coord p from (C.generate _).choose_spec,sub_self]
  have hi := C.partial_kernel h i he
  rw [partial_sub,sub_eq_zero] at hi
  exact hi

def eulerDerivative (h : C.Etale) (i : Fin n) : RingDerivative R where
  op :=
    { toFun := C.derivative i
      map_zero' := by simpa only [map_zero,partial_zero] using C.derivative_aeval h i 0
      map_add' := by
        intro x y
        obtain ⟨p,rfl⟩ := C.generate x
        obtain ⟨q,rfl⟩ := C.generate y
        rw [← map_add,C.derivative_aeval h,C.derivative_aeval h,C.derivative_aeval h,partial_add] }
  product x y := by
    change C.derivative i (x*y) = C.derivative i x*y + x*C.derivative i y
    obtain ⟨p,rfl⟩ := C.generate x
    obtain ⟨q,rfl⟩ := C.generate y
    rw [← map_mul,C.derivative_aeval h,C.derivative_aeval h,C.derivative_aeval h,partial_mul]

def calculus (h : C.Etale) := RingDerivative.calculus (C.eulerDerivative h)

theorem regular (h : C.Etale) : (C.calculus h).Regular R := RingDerivative.regular _

theorem base_derivative (h : C.Etale) (i : Fin n) (x : R) :
    (C.calculus h).base (C.regular h) i x = C.derivative i x := RingDerivative.base_eq (C.eulerDerivative h) _ _

theorem euler (h : C.Etale) : C.Euler (C.calculus h) (C.regular h) := by
  constructor
  · intro i t
    rw [base_derivative,← aeval_C C.coord t,C.derivative_aeval h]
    simp [partialValue]
  · intro i j
    rw [base_derivative,parameter,C.derivative_aeval h,C.partial_parameter h]
    rfl

end SharpPeriods.AlgebraicChart.Affine.Coordinates