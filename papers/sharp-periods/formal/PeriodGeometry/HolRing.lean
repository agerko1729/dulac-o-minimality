module

public import PeriodGeometry.Directions
public import PeriodGeometry.EulerOrder
public import Mathlib.Topology.Germ
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-!
# The domain of holomorphic germs at the origin

The ring operations come from the filter of neighborhoods.
The identity theorem on a small connected ball rules out
zero divisors. Coordinate differentiation acts on germs.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric SharpLN.LN SharpPeriods.Horizontal SharpPeriods.Lattice
open scoped Topology

namespace SharpPeriods.HolomorphicGerm

variable {n : ℕ}

abbrev Ambient (n : ℕ) := Germ (𝓝 (0 : Space n)) ℂ

def includeFun : (Space n → ℂ) →+* Ambient n := Germ.coeRingHom _

def holomorphic (n : ℕ) : Subring (Ambient n) where
  carrier := {x | ∃ f : Space n → ℂ, AnalyticAt ℂ f 0 ∧ includeFun f = x}
  zero_mem' := ⟨0,analyticAt_const,map_zero _⟩
  one_mem' := ⟨1,analyticAt_const,map_one _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,map_add _ f g⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,map_mul _ f g⟩
  neg_mem' := by rintro _ ⟨f,hf,rfl⟩; exact ⟨_,hf.neg,map_neg _ f⟩

abbrev Hol (n : ℕ) := ↥(holomorphic n)

def germ {f : Space n → ℂ} (hf : AnalyticAt ℂ f 0) : Hol n :=
  ⟨includeFun f,f,hf,rfl⟩

def rep (t : Hol n) := t.property.choose

theorem analytic (t : Hol n) : AnalyticAt ℂ (rep t) 0 := t.property.choose_spec.1

theorem germ_rep (t : Hol n) : germ (analytic t) = t := Subtype.ext t.property.choose_spec.2

def origin : Hol n →+* ℂ := Germ.valueRingHom.comp (holomorphic n).subtype

variable {f g : Space n → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)

@[simp] theorem origin_germ : origin (germ hf) = f 0 := rfl

theorem germ_eq : germ hf = germ hg ↔ f =ᶠ[𝓝 0] g := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

theorem germ_zero : germ hf = 0 ↔ ∀ᶠ z in 𝓝 0, f z = 0 :=
  germ_eq hf (analyticAt_const : AnalyticAt ℂ (fun _ : Space n => (0 : ℂ)) 0)

theorem germ_add : germ (hf.add hg) = germ hf + germ hg := rfl

theorem germ_mul : germ (hf.mul hg) = germ hf * germ hg := rfl

theorem germ_neg : germ hf.neg = -germ hf := rfl

theorem unit_germ (h : f 0 ≠ 0) : IsUnit (germ hf) := by
  refine isUnit_iff_exists_inv.mpr ⟨germ (hf.inv h),?_⟩
  rw [← germ_mul]
  exact (germ_eq _ analyticAt_const).mpr ((hf.continuousAt.eventually_ne h).mono fun _ ht => mul_inv_cancel₀ ht)

theorem unit_iff (t : Hol n) : IsUnit t ↔ origin t ≠ 0 := by
  refine ⟨fun h => (h.map origin).ne_zero,?_⟩
  rw [← germ_rep t,origin_germ]
  exact unit_germ (analytic t)

def constant : ℂ →+* Hol n where
  toFun z := germ (analyticAt_const : AnalyticAt ℂ (fun _ : Space n => z) 0)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def coord (j : Fin n) := germ (proj_analytic j 0)

theorem eq_zero_or_eq_zero (h : germ hf * germ hg = 0) : germ hf = 0 ∨ germ hg = 0 := by
  rw [← germ_mul,germ_zero] at h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and h))
  by_cases he : ∀ x ∈ ball (0 : Space n) r, f x = 0
  · exact Or.inl ((germ_zero _).mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) he))
  push Not at he
  obtain ⟨x,hx,hf'⟩ := he
  have hg' : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx,(hs hx).1.continuousAt.eventually_ne hf'] with y hy hy'
    exact (mul_eq_zero.mp (hs hy).2.2).resolve_left hy'
  have ha : AnalyticOnNhd ℂ g (ball (0 : Space n) r) := fun _ hz => (hs hz).2.1
  have he' := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hx hg'
  exact Or.inr ((germ_zero _).mpr (Filter.mem_of_superset (ball_mem_nhds _ hr) he'))

instance : NoZeroDivisors (Hol n) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    rw [← germ_rep x,← germ_rep y] at h ⊢
    exact eq_zero_or_eq_zero _ _ h

instance : IsDomain (Hol n) := NoZeroDivisors.to_isDomain _

def partialValue (i : Fin n) (x : Hol n) := germ (direction_analytic (analytic x) i)

theorem partial_germ (i : Fin n) :
    partialValue i (germ hf) = germ (direction_analytic hf i) := by
  apply (germ_eq _ _).mpr
  have he := (germ_eq _ _).mp (germ_rep (germ hf))
  exact (eventually_eventually_nhds.mpr he).mono fun _ hy => direction_congr hy i

theorem partial_constant (i : Fin n) (c : ℂ) : partialValue i (constant c) = 0 := by
  unfold constant
  change partialValue i (germ (analyticAt_const : AnalyticAt ℂ (fun _ : Space n => c) 0)) = 0
  rw [partial_germ,germ_zero]
  exact Eventually.of_forall fun _ => by simp [direction]

theorem partial_add (i : Fin n) (x y : Hol n) :
    partialValue i (x+y) = partialValue i x + partialValue i y := by
  rw [← germ_rep x,← germ_rep y,← germ_add,partial_germ,partial_germ,partial_germ,← germ_add]
  apply (germ_eq _ _).mpr
  filter_upwards [(analytic x).eventually_analyticAt,(analytic y).eventually_analyticAt] with z hx hy
  simp only [direction,fderiv_add hx.differentiableAt hy.differentiableAt,_root_.add_apply,Pi.add_apply]

theorem partial_mul (i : Fin n) (x y : Hol n) :
    partialValue i (x*y) = partialValue i x * y + x * partialValue i y := by
  rw [← germ_rep x,← germ_rep y,← germ_mul,partial_germ,partial_germ,partial_germ,
    ← germ_mul,← germ_mul,← germ_add]
  apply (germ_eq _ _).mpr
  filter_upwards [(analytic x).eventually_analyticAt,(analytic y).eventually_analyticAt] with z hx hy
  exact direction_mul hx.differentiableAt hy.differentiableAt _

def derivative (i : Fin n) : RingDerivative (Hol n) where
  op := { toFun := partialValue i, map_zero' := partial_constant i 0, map_add' := partial_add i }
  product := partial_mul i

theorem derivative_coord : RingDerivative.Transverse (derivative (n := n)) coord := by
  intro i j
  change partialValue i (germ (proj_analytic j 0)) = _
  rw [partial_germ]
  split
  next h =>
    subst j
    exact (germ_eq _ analyticAt_const).mpr (Eventually.of_forall (direction_proj i))
  next h =>
    apply (germ_zero _).mpr
    refine Eventually.of_forall fun z => direction_eq_of_slice (proj_analytic j z).differentiableAt i ?_
    simp only [Function.update_of_ne (Ne.symm h)]
    exact hasDerivAt_const _ _

theorem coord_ne (i : Fin n) : coord i ≠ 0 := by
  intro h
  have he := derivative_coord i i
  rw [h,map_zero,ite_eq_left rfl] at he
  exact zero_ne_one he

end SharpPeriods.HolomorphicGerm