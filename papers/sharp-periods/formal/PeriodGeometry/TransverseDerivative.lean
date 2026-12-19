module

public import PeriodGeometry.Meromorphic

@[expose] public section

/-!
# Meromorphic differentiation at a marked place

Specialization is compatible with the analytic pullback
and with the Euler derivative transverse to the axis.
The argument differentiates one cleared identity.
-/

noncomputable section

set_option autoImplicit false

open Set Filter SharpLN.LN SharpPeriods.HolomorphicGerm SharpPeriods.Lattice SharpPeriods.Horizontal
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

theorem generic_lift : Tendsto D.lift D.generic (𝓝[A.good] D.center) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · rw [← D.lift_zero]
    exact D.germ_analytic.continuousAt.mono_left (D.near_le _)
  filter_upwards [large_near.filter_mono (D.near_le _),eventually_all.mpr D.generic_coord] with z hz hh
  exact D.into_good ⟨hz,fun i _ => hh i⟩

theorem mer_of_link {c : D.Ring} {t : D.Field} {f : Space (n+a) → ℂ}
    (hc : D.Support c) (ht : D.Link c t f) : D.Mer t (f ∘ D.lift) := by
  obtain ⟨k,b,hb,hf⟩ := ht
  have hu := (hc.pow k).map_ne
  have he : t = D.mapRing b / D.mapRing (c^k) := (eq_div_iff hu).mpr ((mul_comm ..).trans hb.symm)
  rw [he]
  have ha : D.Mer (D.mapRing b) ((D.repr b).value ∘ D.lift) :=
    (D.mer_map b).trans (D.generic_of_eval (D.eval_repr b))
  have hd : D.Mer (D.mapRing (c^k)) ((D.repr (c^k)).value ∘ D.lift) :=
    (D.mer_map _).trans (D.generic_of_eval (D.eval_repr _))
  refine (ha.div hd hu).congr ?_
  have hx : ∀ᶠ x in 𝓝[A.good] D.center, (D.repr b).value x = (D.repr (c^k)).value x * f x :=
    D.trace_eq.mp hf
  filter_upwards [D.generic_lift.eventually hx,hd.ne hu] with z hz hn
  change (D.repr b).value (D.lift z) / (D.repr (c^k)).value (D.lift z) = f (D.lift z)
  rw [hz]
  exact mul_div_cancel_left₀ _ hn

theorem mer_analytic {t : D.Field} {f : Space n → ℂ} (h : D.Mer t f) :
    ∀ᶠ z in D.generic, AnalyticAt ℂ f z := by
  obtain ⟨g,hg,ha⟩ := D.meromorphic t
  filter_upwards [ha,D.near_open (hg.observe h rfl)] with z hz he
  exact hz.congr he

variable (i : Fin n) (hi : i.val < D.s)

def transverse (i : Fin n) (f : Space n → ℂ) (z : Space n) := z i * direction i f z

include hi in
theorem mer_derivative_map (t : D.Ring) :
    D.Mer (D.calculus.diff (D.order.symm i) (D.mapRing t)) (transverse i (D.localVal t)) := by
  rw [show D.calculus.diff _ (D.mapRing t) = D.mapRing (D.δ _ t) from
    (D.calculus.base_eq D.regular_ring _ _).symm,D.euler_transverse i hi,map_mul]
  have hv : D.Mer (D.mapRing ((D.params.diff i).op t)) (direction i (D.localVal t)) := by
    refine (D.mer_map _).congr (Filter.Eventually.filter_mono (D.near_le _) ?_)
    apply Germ.coe_eq.mp
    change includeFun _ = includeFun _
    rw [D.val_germ]
    rfl
  exact (D.mer_parameter i).mul hv

include hi in
theorem mer_derivative {t : D.Field} {f : Space n → ℂ} (h : D.Mer t f) :
    D.Mer (D.calculus.diff (D.order.symm i) t) (transverse i f) := by
  let δ := D.calculus.diff (D.order.symm i)
  obtain ⟨⟨p,q⟩,he⟩ := IsLocalization.surj (nonZeroDivisors D.Ring) t
  have hn : D.mapRing q ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero q.property)
  have he' : δ t = (δ (D.mapRing p) - t * δ (D.mapRing q)) / D.mapRing q := by
    rw [eq_div_iff hn,eq_sub_iff_add_eq,← D.calculus.product]
    exact congrArg δ he
  rw [he']
  have hm := ((D.mer_derivative_map i hi p).sub (h.mul (D.mer_derivative_map i hi q))).div (D.mer_map q) hn
  refine hm.congr ?_
  have hh := (h.mul (D.mer_map q)).observe (D.mer_map p) he
  filter_upwards [D.near_open hh,D.mer_analytic h,D.mer_analytic (D.mer_map q),(D.mer_map q).ne hn] with z hz hf hq hn
  have h₂ := direction_congr hz i
  rw [direction_mul hf.differentiableAt hq.differentiableAt] at h₂
  change (z i * direction i (D.localVal p) z - f z * (z i * direction i (D.localVal q) z)) /
    D.localVal q z = z i * direction i f z
  rw [div_eq_iff hn,← h₂]
  ring

end SharpPeriods.AlgebraicChart.Affine.Disc