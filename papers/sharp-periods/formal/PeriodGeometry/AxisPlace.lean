module

public import PeriodGeometry.PuncturedRing

@[expose] public section

/-!
# The valuation of a transverse coordinate

The parameter is a uniformizer at its principal prime.
Every regular parameter pulls back to a unit times a
nonnegative power there. In the transverse direction
the induced logarithmic derivative reduces to that
integer modulo the parameter.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing IsDiscreteValuationRing SharpLN.LN SharpPeriods.Lattice

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n)

def prime := Ideal.span {D.normalized i}

instance : (D.prime i).IsPrime := D.params.prime i

abbrev At := Localization.AtPrime (D.prime i)

instance : IsDiscreteValuationRing (D.At i) := principal_dvr _ (D.params.nonzero i) rfl

def generator := algebraMap D.Ring (D.At i) (D.normalized i)

theorem generated : maximalIdeal (D.At i) = Ideal.span {D.generator i} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (D.prime i) (D.At i)]
  change Ideal.map _ (Ideal.span {D.normalized i}) = _
  rw [Ideal.map_span,image_singleton]
  rfl

theorem uniformizer : Irreducible (D.generator i) := (irreducible_iff_uniformizer _).mpr (D.generated i)

def parameter := D.mapRing (D.normalized i)

theorem parameter_eq : D.parameter i = algebraMap (D.At i) D.Field (D.generator i) :=
  IsScalarTower.algebraMap_apply _ _ _ _

theorem parameter_ne : D.parameter i ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (D.params.nonzero i)

theorem factor_axis (t : D.Ring) (ht : t ≠ 0) :
    ∃ (m : ℕ) (u v : D.Ring), u ∉ D.prime i ∧ v ∉ D.prime i ∧ t*v = D.normalized i ^ m * u := by
  let g := algebraMap D.Ring (D.At i)
  have hg : Function.Injective g := by
    intro x y he
    apply IsFractionRing.injective D.Ring D.Field
    simp only [IsScalarTower.algebraMap_apply D.Ring (D.At i) D.Field]
    rw [he]
  have hn : g t ≠ 0 := (map_ne_zero_iff _ hg).mpr ht
  obtain ⟨m,w,hw⟩ := eq_unit_mul_pow_irreducible hn (D.uniformizer i)
  obtain ⟨⟨u,v⟩,hu⟩ := IsLocalization.surj (D.prime i).primeCompl (w : D.At i)
  have hu' : IsUnit (g u) := hu ▸ w.isUnit.mul (IsLocalization.map_units (D.At i) v)
  refine ⟨m,u,v,(IsLocalization.AtPrime.isUnit_to_map_iff _ _ _).mp hu',v.2,hg ?_⟩
  rw [map_mul,map_mul,map_pow,hw,mul_comm (w:D.At i),mul_assoc,hu]
  rfl

variable (hi : i.val < D.s)

include hi in
theorem euler_transverse (x : D.Ring) :
    D.δ (D.order.symm i) x = D.normalized i * (D.params.diff i).op x := by
  have he : A.u D.center (D.order.symm i) = 0 := (D.first _).mp (by simpa using hi)
  rw [derive,marked_rule,he,map_zero,zero_add,Equiv.apply_symm_apply,mul_right_comm _ (D.normalized i),
    ← map_mul,mul_inv_cancel₀ D.scale_ne,map_one,one_mul]

include hi in
theorem derivative_parameter : D.calculus.diff (D.order.symm i) (D.parameter i) = D.parameter i := by
  change D.calculus.diff _ (algebraMap D.Ring D.Field _) = _
  rw [← D.calculus.base_eq D.regular_ring]
  change D.mapRing (D.δ _ _) = _
  rw [D.euler_transverse i hi]
  have he : (D.params.diff i).op (D.normalized i) = 1 := by
    change (D.params.diff i).op (D.params.param i) = 1
    rw [D.params.transverse,ite_eq_left rfl]
  rw [he,mul_one]; rfl

include hi in
theorem transverse_regular (x : D.Field) (hx : InRing (D.At i) x) :
    InRing (D.At i) (D.calculus.diff (D.order.symm i) x / D.parameter i) := by
  let F := D.calculus
  let k := D.order.symm i
  let T := D.At i
  have hh (u : D.Ring) : InRing T (F.diff k (D.mapRing u) / D.parameter i) := by
    rw [show F.diff k (D.mapRing u) = D.mapRing (D.δ k u) from (F.base_eq D.regular_ring k u).symm,
      D.euler_transverse i hi,map_mul,← parameter,mul_div_cancel_left₀ _ (D.parameter_ne i)]
    exact (InRing.map _).tower T
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (D.prime i).primeCompl v
  let x := algebraMap T D.Field v
  have he' : x * D.mapRing b = D.mapRing a := by
    unfold mapRing
    rw [IsScalarTower.algebraMap_apply D.Ring T D.Field b,← map_mul,he,← IsScalarTower.algebraMap_apply]
  have he'' := congrArg (F.diff k) he'
  rw [F.product] at he''
  refine InRing.of_unit_mul (IsLocalization.map_units T b) ?_
  rw [← IsScalarTower.algebraMap_apply]
  have h : F.diff k x / D.parameter i * D.mapRing b =
      F.diff k (D.mapRing a) / D.parameter i - x * (F.diff k (D.mapRing b) / D.parameter i) := by
    rw [← he'']
    ring
  change InRing T (F.diff k x / D.parameter i * D.mapRing b)
  rw [h]
  exact (hh a).sub ((InRing.map v).mul (hh b))

include hi in
theorem log_order (x : D.Field) (hx : InRing (D.At i) x) (hn : x ≠ 0) :
    ∃ m : ℕ, InRing (D.At i) (x / D.parameter i ^ m) ∧
      InRing (D.At i) ((D.calculus.diff (D.order.symm i) x / x - m) / D.parameter i) := by
  let g := algebraMap (D.At i) D.Field
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨m,w,rfl⟩ := eq_unit_mul_pow_irreducible (IsFractionRing.to_map_eq_zero_iff.not.mp hn) (D.uniformizer i)
  have hw : g (w : D.At i) ≠ 0 := (w.isUnit.map g).ne_zero
  rw [map_mul,map_pow,← D.parameter_eq]
  refine ⟨m,?_,?_⟩
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (D.parameter_ne i))]
    exact InRing.map _
  rw [D.calculus.log_mul _ hw (pow_ne_zero _ (D.parameter_ne i)),D.calculus.log_pow _ (D.parameter_ne i),
    D.derivative_parameter i hi,div_self (D.parameter_ne i),one_mul,add_sub_cancel_right,div_right_comm]
  apply InRing.of_unit_mul w.isUnit
  rw [div_mul_cancel₀ _ hw]
  exact D.transverse_regular i hi _ (InRing.map _)

end SharpPeriods.AlgebraicChart.Affine.Disc