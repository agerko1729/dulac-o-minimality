module

public import PeriodStokes.Facets

@[expose] public section

/-!
# Volume preservation under reindexing the top face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

variable {n : ℕ}

theorem simplex_pos (n : ℕ) : 0 < volume.real (simplex n) := by
  let x : RealSpace n := fun _ => 1/((n : ℝ)+1)
  have hs : total n x < 1 := by
    simp only [total_apply,x,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have h : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i := eventually_all.mpr (fun i =>
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by dsimp [x]; positivity))
  have hi : x ∈ interior (simplex n) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h,(total n).continuous.continuousAt.eventually_lt continuousAt_const hs] with y hy hu
    exact ⟨fun i => (hy i).le,by simpa only [total_apply] using hu.le⟩
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume ⟨x,hi⟩).trans_le
    (measure_mono interior_subset)).ne' (compact_simplex n).measure_lt_top.ne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The change of variables formula applied to one shows that
an affine automorphism of a simplex preserves its volume. -/
theorem integral_affine {f : RealSpace n → RealSpace n} {A : RealSpace n →L[ℝ] RealSpace n}
    (h : ∀ x, HasFDerivAt f A x) (hb : BijOn f (simplex n) (simplex n)) (g : RealSpace n → E) :
    ∫ x in simplex n, g (f x) = ∫ x in simplex n, g x := by
  have hs := (compact_simplex n).isClosed.measurableSet
  have hd : ∀ x ∈ simplex n, HasFDerivWithinAt f A (simplex n) x := fun x _ => (h x).hasFDerivWithinAt
  have ha := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hb.injOn (fun _ => (1 : ℝ))
  simp only [hb.image_eq,smul_eq_mul,mul_one,setIntegral_const] at ha
  have he : |A.det| = 1 := by
    apply mul_left_cancel₀ (simplex_pos n).ne'
    simpa only [mul_one] using ha.symm
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hb.injOn g
  simpa only [hb.image_eq,he,one_smul] using hh.symm

def reindex (i j : Fin (n+1)) (x : RealSpace n) := j.removeNth (top i x)

theorem top_reindex (i j : Fin (n+1)) (x : RealSpace n) : top j (reindex i j x) = top i x :=
  top_remove _ _ (total_top i x)

theorem reindex_self (i j : Fin (n+1)) (x : RealSpace n) : reindex j i (reindex i j x) = x := by
  change i.removeNth (top j _) = x
  rw [top_reindex,remove_top]

theorem reindex_bij (i j : Fin (n+1)) : BijOn (reindex i j) (simplex n) (simplex n) :=
  ⟨fun _ hx => remove_mem j (top_mem i hx),
    (Function.LeftInverse.injective (reindex_self i j)).injOn,
    fun x hx => ⟨reindex j i x,remove_mem i (top_mem j hx),reindex_self j i x⟩⟩

theorem integral_top (i j : Fin (n+1)) (g : RealSpace (n+1) → E) :
    ∫ x in simplex n, g (top i x) = ∫ x in simplex n, g (top j x) := by
  have h (x : RealSpace n) : HasFDerivAt (reindex i j) ((rows j.succAbove).comp (upperMap i)) x :=
    (rows j.succAbove).hasFDerivAt.comp x (top_derivative i x)
  simpa only [Function.comp_apply,top_reindex] using integral_affine h (reindex_bij i j) (g ∘ top j)

end SharpPeriods.Stokes
