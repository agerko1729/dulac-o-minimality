module

public import PeriodGeometry.HolRing
public import PeriodGeometry.Rational

@[expose] public section

/-!
# The affine local ring inside the holomorphic germs

The holomorphic parameterization need not be rational.
The image of the localized polynomial ring on its graph
is Noetherian, local and a domain. Representatives are
fractions in the ambient coordinates with denominator
nonzero at the center.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.Boxes SharpPeriods.AlgebraicChart
open scoped Topology

namespace SharpPeriods.HolomorphicGerm

variable {n m : ℕ} {Y : Space n → Space m} (h : AnalyticAt ℂ Y 0)

def poly : CPoly m →+* Hol n where
  toFun p := germ ((eval_analytic p _).comp h)
  map_one' := (germ_eq _ analyticAt_const).mpr (Eventually.of_forall fun _ => map_one _)
  map_zero' := (germ_zero _).mpr (Eventually.of_forall fun _ => map_zero _)
  map_add' p q := by
    rw [← germ_add]
    exact (germ_eq _ _).mpr (Eventually.of_forall fun _ => map_add _ _ _)
  map_mul' p q := by
    rw [← germ_mul]
    exact (germ_eq _ _).mpr (Eventually.of_forall fun _ => map_mul _ _ _)

theorem poly_origin (p : CPoly m) : origin (poly h p) = MvPolynomial.eval (Y 0) p := rfl

def atCenter := MvPolynomial.eval (Y 0)

def denominators (Y : Space n → Space m) := (nonZeroDivisors ℂ).comap (atCenter (Y := Y))

def affine : Subring (Hol n) where
  carrier := {x | ∃ p q, q ∈ denominators Y ∧ poly h p = poly h q * x}
  zero_mem' := ⟨0,1,(denominators Y).one_mem,by simp⟩
  one_mem' := ⟨1,1,(denominators Y).one_mem,by simp⟩
  neg_mem' := by
    rintro x ⟨p,q,hq,he⟩
    exact ⟨-p,q,hq,by rw [map_neg,he,mul_neg]⟩
  add_mem' := by
    rintro x y ⟨p,q,hq,he⟩ ⟨s,t,ht,he'⟩
    refine ⟨p*t+s*q,q*t,(denominators Y).mul_mem hq ht,?_⟩
    simp only [map_add,map_mul,he,he']
    ring
  mul_mem' := by
    rintro x y ⟨p,q,hq,he⟩ ⟨s,t,ht,he'⟩
    exact ⟨p*s,q*t,(denominators Y).mul_mem hq ht,by rw [map_mul,map_mul,he,he',mul_mul_mul_comm]⟩

abbrev Local := ↥(affine h)

def polynomial : CPoly m →+* Local h :=
  (poly h).codRestrict (affine h) fun p => ⟨p,1,(denominators Y).one_mem,by rw [map_one,one_mul]⟩

def value : Local h →+* ℂ := origin.comp (affine h).subtype

def scalar : ℂ →+* Local h := (polynomial h).comp MvPolynomial.C

theorem scalar_eq (c : ℂ) : (scalar h c).val = constant c :=
  (germ_eq ((eval_analytic (MvPolynomial.C c) _).comp h) analyticAt_const).mpr
    (Eventually.of_forall fun _ => MvPolynomial.eval_C ..)

@[simp] theorem value_poly (p : CPoly m) : value h (polynomial h p) = MvPolynomial.eval (Y 0) p := rfl

@[simp] theorem value_scalar (c : ℂ) : value h (scalar h c) = c := MvPolynomial.eval_C ..

theorem den_iff (q : CPoly m) : q ∈ denominators Y ↔ MvPolynomial.eval (Y 0) q ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

theorem local_unit (t : Local h) : IsUnit t ↔ value h t ≠ 0 := by
  refine ⟨fun hx => (hx.map (value h)).ne_zero,fun ht => ?_⟩
  obtain ⟨p,q,hq,he⟩ := t.property
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp ((unit_iff t.val).mpr ht)
  have hp : p ∈ denominators Y := by
    rw [den_iff,← poly_origin h,he,map_mul]
    exact mul_ne_zero ((den_iff q).mp hq) ht
  have hh : w ∈ affine h := ⟨q,p,hp,by rw [he,mul_assoc,hw,mul_one]⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨w,hh⟩,Subtype.ext hw⟩

instance : IsLocalRing (Local h) where
  isUnit_or_isUnit_of_add_one {a b} he := by
    rw [local_unit,local_unit]
    by_cases ha : value h a = 0
    · right
      have hb := congrArg (value h) he
      rw [(value h).map_add,(value h).map_one,ha,zero_add] at hb
      rw [hb]; exact one_ne_zero
    · exact Or.inl ha

theorem local_maximal (t : Local h) : t ∈ IsLocalRing.maximalIdeal (Local h) ↔ value h t = 0 := by
  rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,local_unit,not_not]

theorem nat_unit (k : ℕ) (hk : k ≠ 0) : IsUnit (k : Local h) := by
  rw [local_unit,map_natCast]
  exact Nat.cast_ne_zero.mpr hk

theorem den_unit (q : denominators Y) : IsUnit (polynomial h q) :=
  (local_unit h _).mpr ((den_iff _).mp q.2)

def lift : Localization (denominators Y) →+* Local h := IsLocalization.lift (den_unit h)

theorem surjective : Function.Surjective (lift h) := by
  intro t
  obtain ⟨p,q,hq,he⟩ := t.property
  exact ⟨IsLocalization.mk' _ p ⟨q,hq⟩,(IsLocalization.lift_mk'_spec (den_unit h) p t ⟨q,hq⟩).mpr (Subtype.ext he)⟩

instance : IsNoetherianRing (Local h) := isNoetherianRing_of_surjective _ _ (lift h) (surjective h)

theorem fraction_eq (p : Fraction m) (hp : p.regular (Y 0)) :
    poly h p.num = poly h p.den * germ ((p.analytic hp).comp h) := by
  change germ ((eval_analytic p.num _).comp h) = germ ((eval_analytic p.den _).comp h) * _
  rw [← germ_mul]
  apply (germ_eq _ _).mpr
  exact (((eval_analytic p.den _).comp h).continuousAt.eventually_ne hp).mono
    fun _ hx => (mul_div_cancel₀ _ hx).symm

def fraction (p : Fraction m) (hp : p.regular (Y 0)) : Local h :=
  ⟨germ ((p.analytic hp).comp h),p.num,p.den,(den_iff _).mpr hp,fraction_eq h p hp⟩

theorem represented (t : Local h) : ∃ p : Fraction m, ∃ hp : p.regular (Y 0), fraction h p hp = t := by
  obtain ⟨p,q,hq,he⟩ := t.property
  let P : Fraction m := ⟨p,q⟩
  have hP : P.regular (Y 0) := (den_iff _).mp hq
  refine ⟨P,hP,Subtype.ext ?_⟩
  exact mul_left_cancel₀ ((unit_iff (poly h q)).mpr hP).ne_zero ((fraction_eq h P hP).symm.trans he)

def representative (t : Local h) := (represented h t).choose

theorem regular (t : Local h) : (representative h t).regular (Y 0) := (represented h t).choose_spec.choose

theorem represents (t : Local h) : fraction h (representative h t) (regular h t) = t :=
  (represented h t).choose_spec.choose_spec

end SharpPeriods.HolomorphicGerm