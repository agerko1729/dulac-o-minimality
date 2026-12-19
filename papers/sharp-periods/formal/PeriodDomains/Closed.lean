module

public import PeriodDomains.ZeroForms
public import SharpLN.SmoothKernelChart
public import SharpLN.SmoothBlocks
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Vanishing differential on a semialgebraic fiber

A function with zero derivative along the fiber is constant
on each smooth piece. There are finitely many pieces. Relative
continuity then makes the function locally constant on the
whole fiber, including the lower-dimensional strata.
-/

set_option autoImplicit false

noncomputable section

open Set Filter SharpLN SharpLN.LN SharpLN.Delineation
open SharpLN.SmoothSA (Patch SA Expr Exprs)
open scoped Topology

namespace SharpPeriods.Boxes

variable {h q D a : ℕ}

private theorem patch_constant (C : Patch h D) (f : RealSpace h → RealSpace q)
    (hf : ∀ x ∈ C.source, HasFDerivWithinAt f (0 : RealSpace h →L[ℝ] RealSpace q) C.source x)
    {x : RealSpace h} (hx : x ∈ C.source) :
    ∀ᶠ y in 𝓝 x, y ∈ C.source → f y = f x := by
  obtain ⟨k, L, g, hg, hd, hin, hout, _⟩ := C.kernel_chart hx
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hin.and (hd.eventually (by simp)))
  let B := Metric.ball (0 : FiberDescent.E k) r
  have hz (y) (hy : y ∈ B) : HasFDerivWithinAt (f ∘ g) (0 : FiberDescent.E k →L[ℝ] RealSpace q) B y := by
    have hgy := ((hB hy).2.differentiableAt (by simp)).hasFDerivAt
    have he := (hf _ (hB hy).1).comp y hgy.hasFDerivWithinAt
      (show MapsTo g B C.source from fun _ ht => (hB ht).1)
    simpa using he
  have hc : Tendsto (fun y => L y - L x) (𝓝 x) (𝓝 0) := by
    simpa using (L.continuous.tendsto x).sub (tendsto_const_nhds (x := L x))
  filter_upwards [hout, hc.eventually (Metric.ball_mem_nhds _ hr)] with y hy hy' hy''
  have he := (convex_ball (0 : FiberDescent.E k) _).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hz t ht).differentiableWithinAt)
    (fun t ht => (hz t ht).fderivWithin (Metric.isOpen_ball.uniqueDiffOn t ht))
    hy' (Metric.mem_ball_self hr)
  simpa only [Function.comp_apply, hy hy'', hg] using he

/-- No smoothness or semialgebraicity of the function is needed
beyond the relative derivative condition. -/
theorem locally_constant_of_zero_derivative {X : Set (RealSpace h)} (hX : SA (· ∈ X))
    {f : RealSpace h → RealSpace q}
    (hf : ∀ x ∈ X, HasFDerivWithinAt f (0 : RealSpace h →L[ℝ] RealSpace q) X x) :
    IsLocallyConstant (fun x : X => f x) := by
  classical
  obtain ⟨D, s, hs, hd, hi⟩ := hX
  obtain ⟨t, ht, hb, hc⟩ := cylindrical s ⟨hs, hd⟩
  have hg := (show Invariant s X from hi).mono ht
  have he (x : RealSpace h) (hx : x ∈ X) (y : RealSpace h) (hy : y ∈ region t x) : f x = f y := by
    obtain ⟨C, hC⟩ := regular_patch hb hc x
    have hsub : C.source ⊆ X := by rw [hC]; exact fun _ hw => (hg _ _ hw).mp hx
    have hp : IsLocallyConstant (fun z : C.source => f z) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      have hpc := patch_constant C f (fun u hu => (hf u (hsub hu)).mono hsub) z.prop
      filter_upwards [(continuous_subtype_val.tendsto z).eventually hpc] with u hu
      exact hu u.prop
    have : PreconnectedSpace C.source := isPreconnected_iff_preconnectedSpace.mp (hC.symm ▸ hc.connected x)
    exact hp.apply_eq_of_preconnectedSpace ⟨x, hC.symm ▸ reg_refl t x⟩ ⟨y, hC.symm ▸ hy⟩
  let I := f '' X
  let J := range (region t)
  have : Finite J := (regions_finite t).to_subtype
  choose x hx heq using fun v : I => v.prop
  let j (v : I) : J := ⟨region t (x v), mem_range_self _⟩
  have hinj : Function.Injective j := by
    intro v w hvw
    have hw : x w ∈ region t (x v) := by
      change x w ∈ (j v).val
      rw [hvw]
      exact reg_refl _ _
    exact Subtype.ext ((heq v).symm.trans ((he _ (hx v) _ hw).trans (heq w)))
  have : Finite I := Finite.of_injective j hinj
  let g : X → I := fun x => ⟨f x, mem_image_of_mem _ x.prop⟩
  have hg : Continuous g := by
    have hcont : ContinuousOn f X := fun x hx => (hf x hx).continuousWithinAt
    exact hcont.domRestrict.subtype_mk _
  exact fun s => (isOpen_discrete (((↑) : I → RealSpace q) ⁻¹' s)).preimage hg

variable {X : RealSpace a → Set (RealSpace h)} {ω : RealSpace a → RealSpace h → RealSpace q}

private theorem fiber_sa (hT : FiberDescent.SignBudget id (zeroFormGraph X ω) D)
    (c : RealSpace a) : SA (· ∈ X c) := by
  let R := fun (x : RealSpace h) (y : RealSpace q) => Fin.append (Fin.append c y) x ∈ zeroFormGraph X ω
  have hp : SA (fun z => R (SmoothSA.left z) (SmoothSA.right z)) := by
    have hG : SA (· ∈ zeroFormGraph X ω) := ⟨_, hT⟩
    apply hG.subst
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp only [Fin.append_left]
        exact Expr.const _
      · simp only [Fin.append_left, Fin.append_right]
        exact SmoothSA.exprs_right _
    · simp only [Fin.append_right]
      exact SmoothSA.exprs_left _
  refine (Delineation.eliminate.qe.ex hp).congr fun x => ?_
  simp [R, zeroFormGraph]

/-- Closedness in the differential sense suffices for the
local constancy used in the period theorem. -/
theorem closed_zero_form (hT : FiberDescent.SignBudget id (zeroFormGraph X ω) D)
    (c : RealSpace a)
    (hω : ∀ x ∈ X c, HasFDerivWithinAt (ω c) (0 : RealSpace h →L[ℝ] RealSpace q) (X c) x) :
    IsLocallyConstant (fun x : X c => ω c x) :=
  locally_constant_of_zero_derivative (fiber_sa hT c) hω

/-- Equality of the restricted derivatives of the primitive
and relative correction is the cocycle condition on Z. -/
theorem closed_relative_form {Z : RealSpace a → Set (RealSpace h)}
    {f η : RealSpace a → RealSpace h → RealSpace q}
    (hT : FiberDescent.SignBudget id (zeroFormGraph Z (f-η)) D) (c : RealSpace a)
    (hs : Z c ⊆ X c) (α : RealSpace h → RealSpace h →L[ℝ] RealSpace q)
    (hf : ∀ x ∈ X c, HasFDerivWithinAt (f c) (α x) (X c) x)
    (hη : ∀ x ∈ Z c, HasFDerivWithinAt (η c) (α x) (Z c) x) :
    IsLocallyConstant (fun x : Z c => (f-η) c x) := by
  apply closed_zero_form hT c
  intro x hx
  simpa only [Pi.sub_apply, sub_self] using ((hf _ (hs hx)).mono hs).sub (hη x hx)

end SharpPeriods.Boxes
