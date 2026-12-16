module

public import DulacOmin.EndpointsWindow
public import Dulac.Dynamics.Collar
public import Dulac.Dynamics.Passage

@[expose] public section

/-!
# Analytic time and outlet coordinate at a transverse intersection

The implicit function argument adapts the scalar event-time proof in
[`Dulac/Dynamics/Passage.lean`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Dulac/Dynamics/Passage.lean),
which credits `FourCycles/AnalyticRay.lean`. The two-column
invertibility check follows Alex Gerko's
[`Hilbert16/Assembly/Box.lean`](https://github.com/agerko1729/hilbert-16-uniform/blob/b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2/Hilbert16/Assembly/Box.lean).
-/

noncomputable section
open Set Function Filter Topology Dulac
open scoped ContDiff
namespace DulacOmin.Transport

theorem invertible_columns (L : Plane →L[ℝ] Plane)
    {v w : Plane} (hv : L (1,0) = v) (hw : L (0,1) = -w) (hn : det v w ≠ 0) : L.IsInvertible := by
  have h (q : Plane) : L q = q.1 • v + q.2 • -w := by
    rw [← hv,← hw,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q hq
    have he := (h q).symm.trans hq
    have h₁ := congrArg (fun z => det z w) he
    have h₂ := congrArg (det v) he
    have hz : q.1 * det v w = 0 := by
      simp [det,-mul_eq_zero] at h₁ ⊢
      linear_combination h₁
    have hz' : q.2 * det v w = 0 := by
      simp [det,-mul_eq_zero] at h₂ ⊢
      linear_combination -h₂
    exact Prod.ext ((mul_eq_zero.mp hz).resolve_right hn) ((mul_eq_zero.mp hz').resolve_right hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

theorem transverse_event {F : Plane → Plane} {j : ℝ → Plane} {r t s : ℝ} {v : Plane}
    (hf : AnalyticAt ℝ F (r,t)) (hj : AnalyticAt ℝ j s) (he : F (r,t) = j s)
    (hd : HasDerivAt (fun z => F (r,z)) v t) (hn : det v (deriv j s) ≠ 0) :
    ∃ g : ℝ → Plane, g r = (t,s) ∧ AnalyticAt ℝ g r ∧
      (∀ᶠ u in 𝓝 r, F (u,(g u).1) = j (g u).2) ∧
      (∀ᶠ p in 𝓝 (r,t,s), F (p.1,p.2.1) = j p.2.2 ↔ g p.1 = p.2) := by
  let h := fun p : ℝ × Plane => F (p.1,p.2.1) - j p.2.2
  have ha : AnalyticAt ℝ h (r,t,s) :=
    (hf.comp_of_eq (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl).sub
      (hj.comp_of_eq (analyticAt_snd.comp analyticAt_snd) rfl)
  let L := fderiv ℝ h (r,t,s) ∘L .inr ℝ ℝ Plane
  have hl : L (1,0) = v := by
    have hp := (hasDerivAt_const t r).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq t hp rfl).unique (hd.sub_const (j s))
  have hr : L (0,1) = -deriv j s := by
    have hp := (hasDerivAt_const s r).prodMk ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq s hp rfl).unique
      (hj.differentiableAt.hasDerivAt.const_sub (F (r,t)))
  have hi := invertible_columns L hl hr hn
  have h₀ : h (r,t,s) = 0 := sub_eq_zero.mpr he
  have hc := ha.contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hω hi,hc.implicitFunction_apply_self hω hi,
    (hc.contDiffAt_implicitFunction hω hi).analyticAt,?_,?_⟩
  · exact (hc.eventually_apply_implicitFunction hω hi).mono fun _ h => sub_eq_zero.mp (h.trans h₀)
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hω hi] with p hp
  rw [h₀] at hp
  exact sub_eq_zero.symm.trans hp

end DulacOmin.Transport
