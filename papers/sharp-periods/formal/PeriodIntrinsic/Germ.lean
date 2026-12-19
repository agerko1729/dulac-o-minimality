module

public import PeriodIntrinsic.Pullback

@[expose] public section

/-!
# Pullbacks along analytic test maps into the fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Stokes Forms

open scoped Topology

variable {a k m n : ℕ} {t : RealSpace a} {S : Set (RealSpace m)}

/-- A test of a differential equation restricted to a locus. -/
structure Test (S : Set (RealSpace m)) (k : ℕ) where
  map : RealSpace k → RealSpace m
  point : RealSpace k
  smooth : ContDiffAt ℝ ⊤ map point
  enters : ∀ᶠ y in 𝓝 point, map y ∈ S

namespace Test

variable (f : Test S k)

def atPoint := f.map f.point

theorem mem : f.atPoint ∈ S := f.enters.self_of_nhds

def restrict (w : Form n m ℂ) := w.compContinuousLinearMap (fderiv ℝ f.map f.point)

def widen {T : Set (RealSpace m)} (h : S ⊆ T) : Test T k :=
  ⟨f.map,f.point,f.smooth,f.enters.mono (fun _ hx => h hx)⟩

end Test

namespace Chart

variable (A : Chart a n m)

def value (t : RealSpace a) (f : Test S k) := pullback (A.surface t ∘ f.map) A.field f.point

def derivative (t : RealSpace a) (f : Test S k) :=
  pullback (A.surface t ∘ f.map) (extDeriv A.field) f.point

namespace Extension

variable {A} {x : RealSpace m} (e : A.Extension t S x)

theorem holds : ∀ᶠ y in 𝓝 x, ∃ e' : A.Extension t S y, e'.lift = e.lift := by
  filter_upwards [e.smooth.eventually (by simp),e.agrees.eventually_nhds] with y hy he
  exact ⟨⟨e.lift,hy,he⟩,rfl⟩

include e in
theorem contains (hx : x ∈ S) : x ∈ A.patch t := (e.agrees.self_of_nhds hx).1

theorem eq (f : Test S k) (hx : f.atPoint = x) :
    e.lift ∘ f.map =ᶠ[𝓝 f.point] A.surface t ∘ f.map := by
  have he : ∀ᶠ y in 𝓝 (f.map f.point), y ∈ S → y ∈ A.patch t ∧ e.lift y = A.surface t y :=
    hx.symm ▸ e.agrees
  filter_upwards [f.smooth.continuousAt.eventually he,f.enters] with y hy hs
  exact (hy hs).2

theorem value (f : Test S k) (hx : f.atPoint = x) :
    f.restrict (e.ambient x) = A.value t f := by
  subst x
  exact (pullback_comp (f.smooth.differentiableAt (by simp)) (e.smooth.differentiableAt (by simp))).trans
    (pullback_congr (e.eq f rfl))

theorem derivative (f : Test S k) (hx : f.atPoint = x) :
    f.restrict (extDeriv e.ambient x) = A.derivative t f := by
  subst x
  have hd : extDeriv e.ambient f.atPoint = pullback e.lift (extDeriv A.field) f.atPoint :=
    extDeriv_pullback (A.smooth.differentiable one_ne_zero _) e.smooth (by simp)
  rw [hd]
  exact (pullback_comp (f.smooth.differentiableAt (by simp)) (e.smooth.differentiableAt (by simp))).trans
    (pullback_congr (e.eq f rfl))

end Extension

end Chart

end SharpPeriods.Intrinsic
