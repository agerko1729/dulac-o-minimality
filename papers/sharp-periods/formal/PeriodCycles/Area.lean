module

public import PeriodVolumes.Signs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Topology.Perfect

@[expose] public section

/-!
# Area on sets with connected fibers

On a measurable piece with connected fibers, any regular
preimage is the only preimage there. The change-of-variables
formula on the regular part gives absolute integrability,
even without a bound on the derivative.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Filter
open scoped Topology

namespace Area

variable {n : ℕ} {S : Set (RealSpace n)} {f : RealSpace n → RealSpace n}
  {D : RealSpace n → RealSpace n →L[ℝ] RealSpace n}

theorem unique_regular {x y : RealSpace n} {A : RealSpace n →L[ℝ] RealSpace n}
    (h : IsPreconnected S) (hx : x ∈ S) (hy : y ∈ S)
    (he : ∀ z ∈ S, f z = f x) (hd : HasFDerivAt f A x) (hr : A.det ≠ 0) : x = y := by
  by_contra hn
  have hp : AccPt x (𝓟 S) := h.preperfect_of_nontrivial ⟨x,hx,y,hy,hn⟩ x hx
  let e := A.toContinuousLinearEquivOfDetNeZero hr
  have ha : ∃ c, AntilipschitzWith c A := by
    rw [← A.coe_toContinuousLinearEquivOfDetNeZero hr]
    exact ⟨_,e.antilipschitzWith⟩
  have hv := hd.eventually_ne (c := f x) ha
  obtain ⟨z,hz,hz'⟩ := ((accPt_iff_frequently_nhdsNE.mp hp).and_eventually hv).exists
  exact hz' (he z hz)

def connectedFibers (f : RealSpace n → RealSpace n) (S : Set (RealSpace n)) :=
  ∀ y, IsPreconnected {x ∈ S | f x = y}

theorem on_piece (hs : MeasurableSet S) (hc : connectedFibers f S)
    (hv : volume (f '' S) ≠ ⊤) (hm : Measurable (fun x => (D x).det))
    (hd : ∀ x ∈ S, (D x).det ≠ 0 → HasFDerivAt f (D x) x) :
    IntegrableOn (fun x => (D x).det) S := by
  let R := {x ∈ S | (D x).det ≠ 0}
  have hR : MeasurableSet R := hs.inter ((measurableSet_eq_fun hm measurable_const).compl)
  have hr : R ⊆ S := fun _ hx => hx.1
  have hj : InjOn f R := by
    intro x hx y hy he
    exact unique_regular (hc (f x)) ⟨hx.1,rfl⟩ ⟨hy.1,he.symm⟩
      (fun _ hz => hz.2) (hd x hx.1 hx.2) hx.2
  have hk := measure_ne_top_of_subset (image_mono hr) hv
  have hh := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hR
    (fun x hx => (hd x hx.1 hx.2).hasFDerivWithinAt) hj (fun _ => (1 : ℝ))).mp
      (integrableOn_const hk)
  have hi : IntegrableOn (fun x => (D x).det) R := by
    apply hh.mono' (hm.aestronglyMeasurable.restrict)
    exact Eventually.of_forall fun x => by simp [Real.norm_eq_abs]
  have hz : IntegrableOn (fun x => (D x).det) (S \ R) := by
    apply (integrable_zero (RealSpace n) ℝ (volume.restrict (S \ R))).congr
    filter_upwards [ae_restrict_mem (hs.diff hR)] with x hx
    exact (not_ne_iff.mp fun hn => hx.2 ⟨hx.1,hn⟩).symm
  exact (hi.union hz).mono_set (by intro x hx; by_cases hm : x ∈ R <;> simp [hx,hm])

/-- Overlaps between the pieces are harmless. -/
def FiniteCover (f : RealSpace n → RealSpace n) (S : Set (RealSpace n)) : Prop :=
  ∃ N, ∃ U : Fin N → Set (RealSpace n),
    (⋃ i, U i) = S ∧ (∀ i, MeasurableSet (U i)) ∧ ∀ i, connectedFibers f (U i)

theorem FiniteCover.integrable (h : FiniteCover f S) (hv : volume (f '' S) ≠ ⊤)
    (hm : Measurable (fun x => (D x).det))
    (hd : ∀ x ∈ S, (D x).det ≠ 0 → HasFDerivAt f (D x) x) :
    IntegrableOn (fun x => (D x).det) S := by
  obtain ⟨N,U,hU,hs,hc⟩ := h
  have hsub (i) : U i ⊆ S := hU ▸ subset_iUnion _ _
  rw [← hU,integrableOn_finite_iUnion]
  exact fun i => on_piece (hs i) (hc i) (measure_ne_top_of_subset (image_mono (hsub i)) hv)
    hm (fun x hx => hd x (hsub i hx))

end Area


end SharpPeriods.Cycles
