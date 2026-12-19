module

public import SharpLN.TransverseSlices
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

@[expose] public section

/-!
# A regular real zero of a holomorphic extension

On a real neighborhood the holomorphic tuple is required to take
the prescribed real values. The derivative then intertwines the
inclusion of the real space with itself. A complex vector has a
unique real and imaginary part, so injectivity over the reals
implies injectivity over the complexes. The tuple is square.
-/

namespace SharpLN.Annular

noncomputable section

set_option autoImplicit false

variable {ι : Type*}

def complexify : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

@[simp] theorem complexify_apply (x : ι → ℝ) (i : ι) : complexify x i = (x i : ℂ) := rfl

theorem complexify_injective : Function.Injective (complexify (ι := ι)) := by
  intro x y h
  funext j
  simpa using congrFun h j

variable [Fintype ι]

/-- Intertwining on real tangent vectors. -/
theorem complexification_deriv {F : (ι → ℂ) → ι → ℂ} {f : (ι → ℝ) → ι → ℝ}
    {x : ι → ℝ} (hF : DifferentiableAt ℂ F (complexify x)) (hf : DifferentiableAt ℝ f x)
    (he : F ∘ complexify =ᶠ[nhds x] complexify ∘ f) (v : ι → ℝ) :
    fderiv ℂ F (complexify x) (complexify v) = complexify (fderiv ℝ f x v) := by
  have h₁ := (hF.hasFDerivAt.restrictScalars ℝ).comp x complexify.hasFDerivAt
  have h₂ := complexify.hasFDerivAt.comp x hf.hasFDerivAt
  have hd := h₁.unique (h₂.congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hd v

theorem bijective_complexification
    (D : (ι → ℂ) →L[ℂ] (ι → ℂ)) (H : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (he : ∀ v, D (complexify v) = complexify (H v))
    (hreg : Function.Injective H) : Function.Bijective D := by
  have h : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change D v = 0 at hv
    let a := fun j => (v j).re
    let b := fun j => (v j).im
    have decomp : v = complexify a + Complex.I • complexify b := by
      funext j
      exact Complex.ext (by simp [a]) (by simp [b])
    rw [decomp, map_add, map_smul, he, he] at hv
    have ha : H a = 0 := by
      funext j
      simpa using congrArg Complex.re (congrFun hv j)
    have hb : H b = 0 := by
      funext j
      simpa using congrArg Complex.im (congrFun hv j)
    rw [decomp, hreg (ha.trans (map_zero H).symm), hreg (hb.trans (map_zero H).symm)]
    simp
  exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩

variable [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}

/-- No quantitative lower bound on the real Jacobian is required. -/
theorem Chain.real_regular (G : Chain A l m B) (T : Tests ι m d)
    {f : (ι → ℝ) → ι → ℝ} {x : ι → ℝ} (hx : complexify x ∈ A.K 1)
    (he : G.system T ∘ complexify =ᶠ[nhds x] complexify ∘ f)
    (hf : DifferentiableAt ℝ f x) (hz : f x = 0) (hreg : Function.Injective (fderiv ℝ f x)) :
    G.IsRegularZero T (complexify x) := by
  have hd := G.system_diff T (A.K_subset_P G.enlarged hx)
  refine ⟨hx, ?_, bijective_complexification _ _ (complexification_deriv hd hf he) hreg⟩
  have h := he.eq_of_nhds
  simpa [hz] using h

end

end SharpLN.Annular
