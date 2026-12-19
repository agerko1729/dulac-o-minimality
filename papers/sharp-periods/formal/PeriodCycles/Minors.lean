module

public import PeriodCycles.Incidence

@[expose] public section

/-!
# Absolute convergence of row minors

The derivatives are Mathlib Fréchet derivatives. They may
be unbounded. The compactness assumption bounds the image
of every coordinate projection.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory Boxes Volumes

variable {n m d : ℕ}

def rows (I : Fin n → Fin m) : RealSpace m →L[ℝ] RealSpace n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (I i)

theorem rows_copy (I : Fin n → Fin m) : Copy (rows I) := ⟨I,fun _ _ => rfl⟩

def minor (I : Fin n → Fin m) (A : RealSpace n →L[ℝ] RealSpace m) := ((rows I).comp A).det

theorem continuous_minor (I : Fin n → Fin m) : Continuous (minor I) :=
  ContinuousLinearMap.continuous_det.comp
    (ContinuousLinearMap.compL ℝ (RealSpace n) (RealSpace m) (RealSpace n) (rows I)).continuous

theorem differentiable_of_minor (I : Fin n → Fin m) {g : RealSpace n → RealSpace m}
    {x : RealSpace n} (h : minor I (fderiv ℝ g x) ≠ 0) : DifferentiableAt ℝ g x := by
  by_contra hn
  unfold minor at h
  rw [fderiv_zero_of_not_differentiableAt hn,ContinuousLinearMap.comp_zero] at h
  let e := (0 : RealSpace n →L[ℝ] RealSpace n).toContinuousLinearEquivOfDetNeZero h
  have he : ∀ y, y = x := fun y => e.injective (by simp [e])
  have hg : g = fun _ => g x := funext fun y => congrArg g (he y)
  rw [hg] at hn
  exact hn (differentiableAt_const _)

theorem minor_integrable (I : Fin n → Fin m) {S : Set (RealSpace n)}
    {g : RealSpace n → RealSpace m} (hg : Signs (mapGraph S g) d)
    (hs : IsCompact S) (hc : ContinuousOn g S) :
    IntegrableOn (fun x => minor I (fderiv ℝ g x)) S := by
  have hf := Area.cover_of_graph (rows_copy I) hg
  have hi : IsCompact ((rows I ∘ g) '' S) := hs.image_of_continuousOn ((rows I).continuous.comp_continuousOn hc)
  refine hf.integrable (D := fun x => (rows I).comp (fderiv ℝ g x)) hi.measure_lt_top.ne
    ((continuous_minor I).measurable.comp (measurable_fderiv ℝ g)) ?_
  exact fun x _ hx => (rows I).hasFDerivAt.comp x (differentiable_of_minor I hx).hasFDerivAt

def frame (n : ℕ) : Fin n → RealSpace n := Pi.basisFun ℝ (Fin n)

def columns (A : RealSpace n →L[ℝ] RealSpace m) := A ∘ frame n

theorem minor_eq (I : Fin n → Fin m) (A : RealSpace n →L[ℝ] RealSpace m) :
    minor I A = (Matrix.of (fun i j => columns A i (I j))).det := by
  let B := ((rows I).comp A).toLinearMap
  have h := (Pi.basisFun ℝ (Fin n)).det_comp B (Pi.basisFun ℝ (Fin n))
  rw [Module.Basis.det_self,mul_one,Pi.basisFun_det_apply] at h
  exact h.symm


end SharpPeriods.Cycles
