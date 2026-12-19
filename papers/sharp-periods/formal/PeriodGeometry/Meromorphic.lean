module

public import PeriodGeometry.GenericAxis
public import PeriodGeometry.BoundaryLattice

@[expose] public section

/-!
# Specialization from the local fraction field

Meromorphic identities hold at general points off the
marked hyperplanes. Elements of the valuation ring
have holomorphic representatives around a general
point of its hyperplane. Their identities specialize
there by continuity.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.HolomorphicGerm SharpPeriods.Lattice SharpPeriods.Horizontal
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def genericVal : (Space n → ℂ) →+* Germ D.generic ℂ := Germ.coeRingHom _

theorem generic_eq {f g : Space n → ℂ} : D.genericVal f = D.genericVal g ↔ f =ᶠ[D.generic] g := Germ.coe_eq

theorem generic_nonzero {t : D.Ring} (ht : t ≠ 0) : ∀ᶠ z in D.generic, D.localVal t z ≠ 0 :=
  D.near_ne (mem_nonZeroDivisors_iff_ne_zero.mpr ht)

theorem generic_of_eval {t : D.Ring} {f : Space (n+a) → ℂ} (h : D.Eval t f) :
    D.genericVal (D.localVal t) = D.genericVal (f ∘ D.lift) :=
  D.generic_eq.mpr ((D.eval_val h).filter_mono (D.near_le _))

def toGeneric : D.Ring →+* Germ D.generic ℂ where
  toFun t := D.genericVal (D.localVal t)
  map_zero' := D.generic_of_eval Eval.zero
  map_one' := D.generic_of_eval Eval.one
  map_mul' x y := D.generic_eq.mpr ((D.val_mul x y).filter_mono (D.near_le _))
  map_add' x y := D.generic_eq.mpr ((D.val_add x y).filter_mono (D.near_le _))

theorem generic_unit (q : nonZeroDivisors D.Ring) : IsUnit (D.toGeneric q) := by
  refine isUnit_iff_exists_inv.mpr ⟨D.genericVal (D.localVal q)⁻¹,?_⟩
  apply Germ.coe_eq.mpr
  exact (D.near_ne q.property).mono fun _ h => mul_inv_cancel₀ h

def fromField : D.Field →+* Germ D.generic ℂ := IsLocalization.lift D.generic_unit

def Mer (t : D.Field) (f : Space n → ℂ) : Prop := D.fromField t = D.genericVal f

theorem mer_map (t : D.Ring) : D.Mer (D.mapRing t) (D.localVal t) := IsLocalization.lift_eq _ _

theorem mer_embed (c : ℂ) : D.Mer (D.embed c) (fun _ => c) :=
  (D.mer_map _).trans (D.generic_of_eval (D.eval_num c))

theorem mer_parameter (i : Fin n) : D.Mer (D.parameter i) (fun z => z i) :=
  (D.mer_map _).trans (D.generic_eq.mpr ((D.val_normalized i).filter_mono (D.near_le _)))

variable {D} {u v : D.Field} {f g : Space n → ℂ}

namespace Mer

theorem congr (h : D.Mer u f) (he : f =ᶠ[D.generic] g) : D.Mer u g := h.trans (D.generic_eq.mpr he)

theorem observe (h : D.Mer u f) (h' : D.Mer v g) (he : u=v) : f =ᶠ[D.generic] g :=
  D.generic_eq.mp (h.symm.trans ((congrArg D.fromField he).trans h'))

theorem zero : D.Mer 0 (fun _ => 0) := map_zero _

theorem one : D.Mer 1 (fun _ => 1) := map_one _

theorem nat (k : ℕ) : D.Mer (k : D.Field) (fun _ => (k:ℂ)) := by
  simpa only [map_natCast] using D.mer_embed (k:ℂ)

theorem add (h : D.Mer u f) (h' : D.Mer v g) : D.Mer (u+v) (fun z => f z + g z) := by
  change _ = D.genericVal (f+g)
  rw [map_add,map_add,h,h']

theorem sub (h : D.Mer u f) (h' : D.Mer v g) : D.Mer (u-v) (fun z => f z - g z) := by
  change _ = D.genericVal (f-g)
  rw [map_sub,map_sub,h,h']

theorem mul (h : D.Mer u f) (h' : D.Mer v g) : D.Mer (u*v) (fun z => f z * g z) := by
  change _ = D.genericVal (f*g)
  rw [map_mul,map_mul,h,h']

theorem pow (h : D.Mer u f) (k : ℕ) : D.Mer (u^k) (fun z => f z ^ k) := by
  change _ = D.genericVal (f^k)
  rw [map_pow,map_pow,h]

theorem sum {α : Type*} (s : Finset α) {t : α → D.Field} {f : α → Space n → ℂ}
    (h : ∀ i ∈ s, D.Mer (t i) (f i)) :
    D.Mer (∑ i ∈ s, t i) (fun z => ∑ i ∈ s, f i z) := by
  rw [show (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i from funext fun _ => (Finset.sum_apply ..).symm]
  rw [Mer,map_sum,map_sum]
  exact Finset.sum_congr rfl h

theorem ne (h : D.Mer u f) (hn : u ≠ 0) : ∀ᶠ z in D.generic, f z ≠ 0 := by
  have ht := (isUnit_iff_ne_zero.mpr hn).map D.fromField
  rw [h] at ht
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp ht
  induction g using Germ.inductionOn with
  | h g =>
    change D.genericVal f * D.genericVal g = 1 at hg
    rw [← map_mul,← map_one D.genericVal,D.generic_eq] at hg
    exact hg.mono fun _ he => left_ne_zero_of_mul (he.trans_ne one_ne_zero)

theorem div (h : D.Mer u f) (h' : D.Mer v g) (hv : v ≠ 0) : D.Mer (u/v) (f/g) := by
  have hu : IsUnit (D.fromField v) := (isUnit_iff_ne_zero.mpr hv).map _
  apply hu.mul_right_cancel
  rw [← map_mul,div_mul_cancel₀ _ hv,h,h',← map_mul,D.generic_eq]
  exact (h'.ne hv).mono fun _ he => (div_mul_cancel₀ _ he).symm

end Mer

variable (D)

theorem meromorphic (t : D.Field) :
    ∃ f, D.Mer t f ∧ ∀ᶠ z in D.generic, AnalyticAt ℂ f z := by
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors D.Ring) t
  have hn : D.mapRing q ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero q.property)
  rw [(eq_div_iff hn).mpr he]
  refine ⟨_,(D.mer_map p).div (D.mer_map q) hn,?_⟩
  filter_upwards [(D.analytic_val p).eventually_analyticAt.filter_mono (D.near_le _),
    (D.analytic_val q).eventually_analyticAt.filter_mono (D.near_le _),D.near_ne q.property] with z hp hq ht
  exact hp.div hq ht

theorem integral (i : Fin n) (t : D.Field) (ht : InRing (D.At i) t) :
    ∃ f, D.Mer t f ∧ ∀ᶠ z in D.along i, AnalyticAt ℂ f z := by
  obtain ⟨v,hv⟩ := ht
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (D.prime i).primeCompl v
  have hn : D.mapRing q ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr
    (fun h : (q:D.Ring) = 0 => q.property (h.symm ▸ (D.prime i).zero_mem))
  have hh : t = D.mapRing p / D.mapRing q := by
    rw [eq_div_iff hn,← hv,mapRing,IsScalarTower.algebraMap_apply D.Ring (D.At i) D.Field q,← map_mul,he,
      ← IsScalarTower.algebraMap_apply]
  rw [hh]
  refine ⟨_,(D.mer_map p).div (D.mer_map q) hn,?_⟩
  filter_upwards [(D.analytic_val p).eventually_analyticAt.filter_mono (D.near_le _),
    (D.analytic_val q).eventually_analyticAt.filter_mono (D.near_le _),D.near_ne q.property] with z hp hq hq'
  exact hp.div hq hq'

theorem fill_axis (i : Fin n) (he : f =ᶠ[D.generic] g)
    (hc : ∀ᶠ z in D.along i, ContinuousAt f z ∧ ContinuousAt g z) : f =ᶠ[D.along i] g := by
  filter_upwards [hc,D.near_open (D.off_axis i he)] with z hz he
  by_contra hn
  have hne := (hz.1.sub hz.2).eventually_ne (sub_ne_zero.mpr hn)
  have hzero : (fun w : Space n => w i) =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [hne,he] with w hw he
    exact not_ne_iff.mp fun h => hw (sub_eq_zero.mpr (he h))
  have hd := direction_congr hzero i
  rw [direction_proj,direction,fderiv_const_apply,zero_apply] at hd
  exact one_ne_zero hd

end SharpPeriods.AlgebraicChart.Affine.Disc