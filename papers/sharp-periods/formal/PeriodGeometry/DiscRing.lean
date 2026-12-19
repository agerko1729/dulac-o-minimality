module

public import PeriodGeometry.JacobianDerivative
public import PeriodGeometry.AxisPrime
public import PeriodGeometry.LocalDisc

@[expose] public section

/-!
# Rational local rings of the affine discs

The coordinate ring at the center is generated locally by
ambient rational functions. The ordinary partial derivatives
preserve this ring. Every vanishing marked coordinate
generates a prime ideal. This constructs the ring directly
from the chart without choosing its irreducible component.
-/

noncomputable section

set_option autoImplicit false

open Set Filter MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.HolomorphicGerm
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

theorem coordinates_zero : D.coordinate D.center = 0 := by funext i; simp [coordinate]

theorem lift_zero : D.lift 0 = D.center := by
  rw [← D.coordinates_zero,D.lift_coordinate D.inside D.center_inner]

theorem large_zero : (0 : Space n) ∈ polydisc n 32 := fun i => by simp

theorem large_near : ∀ᶠ z in 𝓝 (0 : Space n), z ∈ polydisc n 32 :=
  Cover.disc_open.mem_nhds large_zero

theorem germ_analytic : AnalyticAt ℂ D.lift 0 := D.selector.analytic _ large_zero

theorem lift_near (p : Space (n+a) → Prop) :
    (∀ᶠ z in 𝓝 (0 : Space n), p (D.lift z)) ↔ ∀ᶠ x in 𝓝[A.part] D.center, p x := by
  constructor
  · intro h
    have hc : Tendsto D.coordinate (𝓝 D.center) (𝓝 0) := by
      rw [← D.coordinates_zero]; exact D.continuous_coordinate.tendsto _
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (D.inner_open.mem_nhds D.center_inner),
      (hc.eventually h).filter_mono nhdsWithin_le_nhds] with x hx ht he
    rwa [D.lift_coordinate hx ht] at he
  · intro h
    have hv : Tendsto D.lift (𝓝 0) (𝓝 D.center) := by
      rw [← D.lift_zero]; exact D.germ_analytic.continuousAt
    exact (tendsto_nhdsWithin_iff.mpr ⟨hv,large_near.mono fun _ hz => D.into hz⟩).eventually h

abbrev Ring := Local D.germ_analytic

def pol := polynomial D.germ_analytic

def num := scalar D.germ_analytic

def marked (i : Fin n) := D.pol (A.eqs (i.castAdd a))

def normalized (j : Fin n) :=
  D.num (D.ρ : ℂ)⁻¹ * delta D.germ_analytic (A.eqs ((D.order.symm j).castAdd a))

theorem pol_value (p : CPoly (n+a)) : value D.germ_analytic (D.pol p) = eval D.center p := by
  rw [pol,value_poly,D.lift_zero]

theorem mark_value (i : Fin n) : value D.germ_analytic (D.marked i) = A.u D.center i := D.pol_value _

theorem scale_unit : IsUnit (D.num (D.ρ : ℂ)) := (isUnit_iff_ne_zero.mpr D.scale_ne).map D.num

theorem normalized_rule (i : Fin n) :
    delta D.germ_analytic (A.eqs (i.castAdd a)) = D.num (D.ρ : ℂ) * D.normalized (D.order i) := by
  rw [normalized,Equiv.symm_apply_apply,← mul_assoc,← map_mul,mul_inv_cancel₀ D.scale_ne,map_one,one_mul]

theorem marked_rule (i : Fin n) :
    D.marked i = D.num (A.u D.center i) + D.num (D.ρ : ℂ) * D.normalized (D.order i) := by
  rw [← normalized_rule,delta,D.lift_zero]
  exact (add_sub_cancel _ _).symm

theorem marked_germ (i : Fin n) :
    (D.marked i).val = constant (A.u D.center i) + constant (D.ρ : ℂ) * HolomorphicGerm.coord (D.order i) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact large_near.mono fun _ hz => D.coord hz i

theorem normalized_coord (j : Fin n) : (D.normalized j).val = HolomorphicGerm.coord j := by
  obtain ⟨i,rfl⟩ := D.order.surjective j
  have he := congrArg Subtype.val (D.marked_rule i)
  change (D.marked i).val = (D.num _).val + (D.num _).val * (D.normalized _).val at he
  rw [D.marked_germ,num,scalar_eq,scalar_eq] at he
  exact mul_left_cancel₀ ((unit_iff _).mpr D.scale_ne).ne_zero (add_left_cancel he.symm)

theorem auxiliary_zero (i : Fin a) : D.pol (A.eqs (i.natAdd n)) = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact large_near.mono fun _ hz => (D.into hz).2 i

theorem center_jacobian : IsUnit (matrix A.eqs (D.lift 0)) := by
  rw [D.lift_zero]; exact A.nonsingular _ D.inside.1

theorem maximal_eq :
    RingDerivative.parameters D.normalized = IsLocalRing.maximalIdeal D.Ring := by
  let I := RingDerivative.parameters D.normalized
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply (local_maximal D.germ_analytic _).mpr
    change origin (D.normalized i).val = 0
    rw [D.normalized_coord]; rfl
  apply parameters_generate D.germ_analytic A.eqs D.center_jacobian
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [D.normalized_rule]; exact I.mul_mem_left _ (Ideal.subset_span (mem_range_self _))
  · have hz : eval (D.lift 0) (A.eqs (i.natAdd n)) = 0 := (D.into large_zero).2 i
    rw [delta,hz,map_zero,sub_zero,show polynomial D.germ_analytic _ = _ from D.auxiliary_zero i]
    exact I.zero_mem

theorem preserved (i : Fin n) (x : D.Ring) : partialValue i x.val ∈ affine D.germ_analytic := by
  apply closed_of_jac D.germ_analytic i A.eqs D.center_jacobian _ x
  intro j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · change (derivative i).op (D.marked k).val ∈ _
    have hc (c) : (derivative i).op (constant c) = 0 := partial_constant i c
    rw [D.marked_germ,map_add,(derivative i).product,hc,hc,zero_mul,zero_add,zero_add,derivative_coord]
    split
    · rw [mul_one,← scalar_eq D.germ_analytic]
      exact (D.num _).property
    · rw [mul_zero]; exact (affine D.germ_analytic).zero_mem
  · change (derivative i).op (D.pol _).val ∈ _
    rw [D.auxiliary_zero]
    exact (derivative i).op.map_zero.symm ▸ (affine D.germ_analytic).zero_mem

def params : Parameters D.germ_analytic :=
  ⟨D.normalized,D.normalized_coord,D.maximal_eq,D.preserved⟩

theorem marked_detected (i : Fin n) : Detected (D.marked i) := by
  by_cases h : A.u D.center i = 0
  · rw [marked_rule,h,map_zero,zero_add]
    exact (Detected.unit D.scale_unit).mul (D.params.detected _)
  · exact Detected.unit ((local_unit D.germ_analytic _).mpr (by rwa [D.mark_value]))

end SharpPeriods.AlgebraicChart.Affine.Disc