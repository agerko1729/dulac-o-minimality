module

public import PeriodSphere.Branch
public import PeriodSphere.Lift
public import PeriodSphere.Principal

@[expose] public section

/-!
# The joint lift of the sphere over the complex branch
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

namespace System

variable {a n q : ℕ} (P : System a n q)

def point (s : CSpace a) (y : RealSpace (n+1)) : Point n q :=
  Fin.append (extendReal y) (fun j => root (P.denom s (extendReal y) j))

@[simp] theorem Y_point (s : CSpace a) (y : RealSpace (n+1)) : Y (P.point s y) = extendReal y := Y_append _ _
@[simp] theorem Z_point (s : CSpace a) (y : RealSpace (n+1)) (j : Fin q) :
    Z (P.point s y) j = root (P.denom s (extendReal y) j) := by rw [point,Z_append]

theorem point_mem {s : CSpace a} (hs : s ∈ P.region) {y : RealSpace (n+1)} (hy : y ∈ sphere n) :
    P.system s (P.point s y) = 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [system,Fin.cons_zero,Y_point,extendReal,← Complex.ofReal_pow,← Complex.ofReal_sum]
    exact congrArg Complex.ofReal hy
  simp only [system,Fin.cons_succ,Z_point,Y_point,Pi.one_apply]
  exact root_eqn (hs _ hy j)

theorem point_continuous {s : CSpace a} (hs : s ∈ P.region) {y : RealSpace (n+1)} (hy : y ∈ sphere n) :
    ContinuousAt (fun z : CSpace a × RealSpace (n+1) => P.point z.1 z.2) (s,y) := by
  apply continuousAt_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [point,Fin.append_left]
    exact ((continuous_apply j).comp ((extendReal_continuous _).comp continuous_snd)).continuousAt
  simp only [point,Fin.append_right]
  have hu : Continuous (fun z : CSpace a × RealSpace (n+1) => (z.1,extendReal z.2)) :=
    continuous_fst.prodMk ((extendReal_continuous _).comp continuous_snd)
  have hv := (P.smooth_denom j).continuous.comp hu
  have h := (root_continuous (hs y hy j)).comp_of_eq (hv.continuousAt (x := (s,y))) rfl
  exact h

theorem point_holomorphic {s : CSpace a} (hs : s ∈ P.region) {y : RealSpace (n+1)} (hy : y ∈ sphere n) :
    DifferentiableAt ℂ (fun t => P.point t y) s := by
  apply differentiableAt_pi.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [point,Fin.append_left]; exact differentiableAt_const _
  simp only [point,Fin.append_right]
  have h : ContDiff ℂ ⊤ (fun t => P.denom t (extendReal y) j) :=
    (P.smooth_denom j).comp (f := fun t => (t,extendReal y)) (contDiff_id.prodMk contDiff_const)
  have hd := (root_holomorphic (hs y hy j)).comp s (h.differentiable (by simp) s)
  exact hd

def lift : Lift P.bundle P.branch (sphere n) where
  map := ⟨fun z => write (P.point (read z.1.val) z.2.val),by
    have ht : Continuous (fun z : P.branch × ↥(sphere n) => (read z.1.val,z.2.val)) :=
      ((read_continuous a).comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)
    apply continuous_iff_continuousAt.mpr
    intro z
    have h₁ := P.point_continuous (s := read z.1.val) z.1.property z.2.property
    have h₂ := h₁.comp_of_eq (ht.continuousAt (x := z)) rfl
    have h₃ := (write_continuous (arity n q)).continuousAt.comp h₂
    exact h₃⟩
  mem t y := by
    change P.system _ (read (write _)) = 1
    rw [read_write]
    exact P.point_mem t.2 y.2

end System
end SharpPeriods.Sphere
