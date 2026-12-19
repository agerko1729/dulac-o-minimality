module

public import SharpLN.PhaseTests
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Restriction of the phase rows to the cut

The derivative of the real parametrization is injective and
tangent to the fixed circle. The real rows must have trivial
kernel on this tangent hyperplane. No choice of argument branch
is differentiated.
-/

namespace SharpLN.Annular.Phase

open Strip (β Λ)

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Product ι} {i : ι}
  {B m d : ℕ} {l : ℝ} (S : Phase A B i)

def realChart : (CutVar i → ℝ) → ι → ℂ := S.chart true ∘ complexify

theorem realChart_diff (x : CutVar i → ℝ) : DifferentiableAt ℝ S.realChart x :=
  ((S.chart_diff true _).restrictScalars ℝ).comp _ complexify.differentiableAt

private def coord (a : ℝ) (k : CutVar i) : (CutVar i → ℝ) →L[ℝ] ℂ :=
  (a : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))

private def dU (B : ℕ) (j : ι) : (CutVar i → ℝ) →L[ℝ] ℂ := coord (β B) (.inl j)

private def dV (A : Product ι) (B : ℕ) (j : ι) : (CutVar i → ℝ) →L[ℝ] ℂ :=
  if h : j = i then 0 else coord (if j ∈ A.euler then phaseRadius B else β B) (.inr ⟨j, h⟩)

private theorem V_deriv (x : CutVar i → ℝ) (j : ι) :
    HasFDerivAt (fun t => S.V (complexify t) j) (dV A B j) x := by
  simp only [V, dV]
  by_cases h : j = i
  · simp only [dite_eq_left h]
    exact hasFDerivAt_const _ _
  simp only [dite_eq_right h]
  by_cases hj : j ∈ A.euler
  · simp only [ite_eq_left hj]
    exact (coord (phaseRadius B) (.inr ⟨j, h⟩)).hasFDerivAt
  · simp only [ite_eq_right hj]
    exact (coord (β B) (.inr ⟨j, h⟩)).hasFDerivAt.const_add _

private theorem chart_deriv (x v : CutVar i → ℝ) (j : ι) :
    fderiv ℝ S.realChart x v j =
      if j ∈ A.euler then
        (dV A B j v + S.V (complexify x) j * Complex.I * dU B j v) * S.turn true (complexify x) j
      else dU B j v + Complex.I * dV A B j v := by
  have hu : HasFDerivAt (fun t => S.U (complexify t) j) (dU B j) x :=
    (dU B j).hasFDerivAt.const_add _
  have hv := S.V_deriv x j
  have h := (hasFDerivAt_apply j (S.realChart x)).comp x (S.realChart_diff x).hasFDerivAt
  by_cases hj : j ∈ A.euler
  · have hh := hv.fun_mul (hu.const_mul Complex.I).cexp
    simp only [Function.comp_def, realChart, chart, ite_eq_left hj, turn, signI, ↓reduceIte] at h
    have he := DFunLike.congr_fun (h.unique hh) v
    rw [ite_eq_left hj]
    change fderiv ℝ S.realChart x v j =
      S.V (complexify x) j * (S.turn true (complexify x) j * (Complex.I * dU B j v)) +
        S.turn true (complexify x) j * dV A B j v at he
    rw [he]
    ring
  · have hh := hu.fun_add (hv.const_mul Complex.I)
    simp only [Function.comp_def, realChart, chart, ite_eq_right hj, signI, ↓reduceIte] at h
    rw [ite_eq_right hj]
    exact DFunLike.congr_fun (h.unique hh) v

/-- The circle tangent equation uses only the distinguished coordinate. -/
theorem realChart_tangent (x v : CutVar i → ℝ) :
    ((fderiv ℝ S.realChart x v i) / S.realChart x i).re = 0 := by
  have he : fderiv ℝ S.realChart x v i = (Complex.I * dU B i v) * S.realChart x i := by
    rw [S.chart_deriv, ite_eq_left S.euler]
    simp only [realChart, Function.comp_apply, chart, ite_eq_left S.euler, dV, ↓reduceDIte,
      zero_apply, zero_add]
    ring
  have hz : S.realChart x i ≠ 0 := by
    simp [realChart, chart, S.euler, V, turn, (S.hy.2 i S.euler).1]
  rw [he, mul_div_cancel_right₀ _ hz]
  simp [dU, coord]

omit [Fintype ι] in
private theorem V_im (x : CutVar i → ℝ) (j : ι) : (S.V (complexify x) j).im = 0 := by
  unfold V
  split
  · simp
  · split <;> simp

omit [Fintype ι] in
private theorem dV_im (v : CutVar i → ℝ) (j : ι) : (dV A B j v).im = 0 := by
  unfold dV
  split <;> simp [coord]

/-- All radii are nonzero on the product, including in punctured factors. -/
theorem realChart_injective_deriv {x : CutVar i → ℝ} (hx : complexify x ∈ S.source.P (Λ B)) :
    Function.Injective (fderiv ℝ S.realChart x) := by
  change Function.Injective (fderiv ℝ S.realChart x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ S.realChart x v = 0 at hv
  have hd (j : ι) : (dU B j v).re = 0 ∧ (dV A B j v).re = 0 := by
    have h := congrFun hv j
    rw [S.chart_deriv, Pi.zero_apply] at h
    have hu : (dU B j v).im = 0 := by simp [dU, coord]
    have hv' := dV_im (A := A) (B := B) v j
    by_cases hj : j ∈ A.euler
    · rw [ite_eq_left hj, mul_eq_zero] at h
      have he := h.resolve_right (Complex.exp_ne_zero _)
      have vr : (S.V (complexify x) j).re ≠ 0 := fun hh =>
        (S.radial_bound hx hj).1 (Complex.ext hh (S.V_im x j))
      constructor
      · simpa [hu, hv', S.V_im, vr] using congrArg Complex.im he
      · simpa [hu, hv', S.V_im] using congrArg Complex.re he
    · rw [ite_eq_right hj] at h
      constructor
      · simpa [hv'] using congrArg Complex.re h
      · simpa [hu] using congrArg Complex.im h
  have hb := (Strip.β_pos S.size).ne'
  have hp := (zero_lt_one.trans_le (radius_ge S.size)).ne'
  funext k
  cases k with
  | inl j => simpa [dU, coord, hb] using (hd j).1
  | inr j =>
    by_cases hj : j.val ∈ A.euler <;> simpa [dV, coord, j.property, hj, hp, hb] using (hd j.val).2

private def rowsMap (i : ι) (c : ℂ) : (ι → ℂ) →L[ℝ] (CutVar i → ℝ) :=
  ContinuousLinearMap.pi fun k => match k with
    | .inl j => Complex.imCLM.comp ((if j = i then c else 1) • ContinuousLinearMap.proj j)
    | .inr j => Complex.reCLM.comp (ContinuousLinearMap.proj j.val)

omit [Fintype ι] in
private theorem rowsMap_apply (i : ι) (c : ℂ) (y : ι → ℂ) : rowsMap i c y = rows i c y := by
  funext k
  cases k <;> rfl

/-- Trivial kernel of the real test differential on the circle tangent hyperplane. -/
def Regular (F : (ι → ℂ) → ι → ℂ) (i : ι) (c : ℂ) (y : ι → ℂ) : Prop :=
  ∀ v : ι → ℂ, (v i / y i).re = 0 → rows i c (fderiv ℂ F y v) = 0 → v = 0

theorem chart_regular (G : Chain A l m B) (T : Tests ι m d) (c : ℂ)
    {x : CutVar i → ℝ} (hx : complexify x ∈ S.source.K 1)
    (hz : rows i c (G.system T (S.realChart x)) = 0)
    (hr : Regular (G.system T) i c (S.realChart x)) :
    (S.chain G).IsRegularZero (S.tests T c) (complexify x) := by
  have hp := S.source.K_subset_P (Strip.Λ_gt S.size) hx
  have ha : DifferentiableAt ℂ (G.system T) (S.realChart x) :=
    G.system_diff T (S.in_extension G true hp)
  have hd := (ha.hasFDerivAt.restrictScalars ℝ).comp x (S.realChart_diff x).hasFDerivAt
  have he := (rowsMap i c).hasFDerivAt.comp x hd
  rw [show ⇑(rowsMap i c) = rows i c from funext (rowsMap_apply i c)] at he
  change HasFDerivAt (S.realSystem (G.system T) c) _ x at he
  apply S.real_regular G T c hx he.differentiableAt hz
  change Function.Injective (fderiv ℝ (S.realSystem (G.system T) c) x).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  rw [he.fderiv] at hv
  change rowsMap i c (fderiv ℂ (G.system T) (S.realChart x) (fderiv ℝ S.realChart x v)) = 0 at hv
  rw [rowsMap_apply] at hv
  apply S.realChart_injective_deriv hp
  rw [map_zero]
  exact hr _ (S.realChart_tangent x v) hv

end

end SharpLN.Annular.Phase
