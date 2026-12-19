module

public import PeriodCycles.Minors

@[expose] public section

/-!
# An area bound independent of derivative size

On the regular part of each incidence cell apply
change of variables. Count the cells before any
choice of real coefficients or approximation scale.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n m d M : ℕ} {S : Set (RealSpace n)}
  {f : RealSpace n → RealSpace n} {D : RealSpace n → RealSpace n →L[ℝ] RealSpace n}

theorem area_piece (hs : MeasurableSet S) (hc : Area.connectedFibers f S)
    (hm : Measurable (fun x => (D x).det))
    (hd : ∀ x ∈ S, (D x).det ≠ 0 → HasFDerivAt f (D x) x) :
    ∫⁻ x in S, ENNReal.ofReal |(D x).det| ≤ volume (f '' S) := by
  let R := {x ∈ S | (D x).det ≠ 0}
  have hR := hs.inter ((measurableSet_eq_fun hm (measurable_const (a := 0))).compl)
  have hr : R ⊆ S := fun _ hx => hx.1
  have hj : InjOn f R := fun x hx y hy he =>
    Area.unique_regular (hc (f x)) ⟨hx.1,rfl⟩ ⟨hy.1,he.symm⟩
      (fun _ hz => hz.2) (hd x hx.1 hx.2) hx.2
  have h := lintegral_abs_det_fderiv_eq_addHaar_image volume (show MeasurableSet R from hR)
    (fun x hx => (hd x hx.1 hx.2).hasFDerivWithinAt) hj
  have hz : ∫⁻ x in S \ R, ENNReal.ofReal |(D x).det| = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (hs.diff hR)] with x hx
    have hh : (D x).det = 0 := by_contra (fun hn => hx.2 ⟨hx.1,hn⟩)
    simp [hh]
  have hu := lintegral_union_le (μ := volume) (fun x => ENNReal.ofReal |(D x).det|) R (S \ R)
  rw [union_sdiff_cancel hr,h,hz,add_zero] at hu
  exact hu.trans (measure_mono (image_mono hr))

theorem area_cover (h : Area.BoundedCover f S M) (hm : Measurable (fun x => (D x).det))
    (hd : ∀ x ∈ S, (D x).det ≠ 0 → HasFDerivAt f (D x) x) :
    ∫⁻ x in S, ENNReal.ofReal |(D x).det| ≤ M * volume (f '' S) := by
  obtain ⟨N,hN,U,hU,hs,hc⟩ := h
  have h' (i) : U i ⊆ S := hU ▸ subset_iUnion _ _
  have ht := lintegral_iUnion_le (μ := volume) U (fun x => ENNReal.ofReal |(D x).det|)
  rw [hU,tsum_fintype] at ht
  calc
    _ ≤ _ := ht
    _ ≤ ∑ _ : Fin N, volume (f '' S) := Finset.sum_le_sum (fun i _ =>
      (area_piece (hs i) (hc i) hm (fun x hx => hd x (h' i hx))).trans (measure_mono (image_mono (h' i))))
    _ = N * volume (f '' S) := by simp [nsmul_eq_mul]
    _ ≤ _ := by gcongr

def minorBound (n m d : ℕ) (K : Set (RealSpace m)) (I : Fin n → Fin m) :=
  (Area.countBound (n+(n+m)) (d+2) : ℝ) * volume.real (rows I '' K)

theorem minor_bound (I : Fin n → Fin m) {K : Set (RealSpace m)} {g : RealSpace n → RealSpace m}
    (hg : Signs (mapGraph S g) d) (hs : IsCompact S) (hc : ContinuousOn g S)
    (hk : IsCompact K) (hm : MapsTo g S K) :
    ∫ x in S, |minor I (fderiv ℝ g x)| ≤ minorBound n m d K I := by
  let B := Area.countBound (n+(n+m)) (d+2)
  have hi := minor_integrable I hg hs hc
  have hb := area_cover (Area.bounded_of_graph (rows_copy I) hg)
    (D := fun x => (rows I).comp (fderiv ℝ g x))
    ((continuous_minor I).measurable.comp (measurable_fderiv ℝ g))
    (fun x _ hx => (rows I).hasFDerivAt.comp x (differentiable_of_minor I hx).hasFDerivAt)
  have hw : (rows I ∘ g) '' S ⊆ rows I '' K := by rintro _ ⟨x,hx,rfl⟩; exact ⟨_,hm hx,rfl⟩
  have ht : ENNReal.ofReal (∫ x in S, |minor I (fderiv ℝ g x)|) ≤ B * volume (rows I '' K) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall (fun _ => abs_nonneg _))]
    exact hb.trans (mul_le_mul_right (measure_mono hw) _)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ((hk.image (rows I).continuous).measure_lt_top.ne)) ht
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => abs_nonneg _)),ENNReal.toReal_mul,ENNReal.toReal_natCast] at he
  exact he


end SharpPeriods.Stokes
