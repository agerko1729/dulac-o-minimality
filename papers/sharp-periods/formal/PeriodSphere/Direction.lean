module

public import PeriodSphere.System

@[expose] public section

/-!
# Vertical derivative formulas over the complex numbers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

variable {n q : ℕ}

def yLinear (n q : ℕ) : Point n q →L[ℂ] CSpace (n+1) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd q i))
def zLinear (n q : ℕ) : Point n q →L[ℂ] CSpace q :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.natAdd (n+1) i))

def drops (n q : ℕ) : Point n q →L[ℂ] CSpace n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd q i.succ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x v : E}
  {f g : E → ℂ}

theorem diff_mul (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    fderiv ℂ (fun z => f z * g z) x v = f x * fderiv ℂ g x v + g x * fderiv ℂ f x v := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  rfl

theorem diff_sq (hf : DifferentiableAt ℂ f x) :
    fderiv ℂ (fun z => f z ^ 2) x v = 2 * f x * fderiv ℂ f x v := by
  simp only [pow_two,diff_mul hf hf]
  ring

theorem diff_sum {α : Type*} [Fintype α] {f : α → E → ℂ} (h : ∀ i, DifferentiableAt ℂ (f i) x) :
    fderiv ℂ (fun y => ∑ i, f i y) x v = ∑ i, fderiv ℂ (f i) x v := by
  rw [(HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).hasFDerivAt)).fderiv]
  simp

theorem diff_component {f : E → CSpace n} (h : DifferentiableAt ℂ f x) (i : Fin n) :
    fderiv ℂ f x v i = fderiv ℂ (fun z => f z i) x v := by
  let p := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i
  change _ = fderiv ℂ (p ∘ f) x v
  rw [(p.hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

theorem diff_coord (j : Fin n) (z w : CSpace n) :
    fderiv ℂ (fun x : CSpace n => x j) z w = w j := by
  rw [(hasFDerivAt_apply j z).fderiv]
  rfl

theorem diff_label {f : CSpace (n+1) → ℂ} {z : Point n q} (h : DifferentiableAt ℂ f (Y z)) (v : Point n q) :
    fderiv ℂ (fun x => f (Y x)) z v = fderiv ℂ f (Y z) (Y v) := by
  exact DFunLike.congr_fun (h.hasFDerivAt.comp z (yLinear n q).hasFDerivAt).fderiv v
end SharpPeriods.Sphere
