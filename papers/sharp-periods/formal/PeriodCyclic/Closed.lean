module

public import PeriodCyclic.Form
public import PeriodStokes.Pairing

@[expose] public section

/-!
# Closedness after pullback to each analytic germ
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open SharpLN.LN Cycles

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Fiber

variable (F : Fiber n d)

theorem pullback (hc : F.clean) {g : E → Ambient n} {h : E → Point n} {x : E}
    (hd : DifferentiableAt ℝ h x) (he : ∀ᶠ y in 𝓝 x, h y ∈ F.cone)
    (hp : project ∘ h =ᶠ[𝓝 x] g) {j : Fin (n+1)} (hj : F.edge (h x) j ≠ 0) :
    (F.omega (g x)).compContinuousLinearMap (fderiv ℝ g x) =
      (F.localForm j (h x)).compContinuousLinearMap (fderiv ℝ h x) := by
  have hn : h x ≠ 0 := by intro hz; simp [edge,hz] at hj
  have hz : project (h x) = g x := hp.eq_of_nhds
  rw [← hp.fderiv_eq,← hz]
  refine ContinuousAlternatingMap.ext fun v => ?_
  change F.omega _ (fun i => fderiv ℝ (project ∘ h) x (v i)) =
    F.localForm j _ (fun i => fderiv ℝ h x (v i))
  rw [F.project_residue hc hd hn he v,local_apply]
  exact F.regular he.self_of_nhds (fun i => F.along hd he (v i)) hj

theorem closed (hc : F.clean) {g : E → Ambient n} {x : E} (hd : ContDiffAt ℝ ⊤ g x)
    (he : ∀ᶠ y in 𝓝 x, g y ∈ F.locus) (v : Fin (n+1) → E) :
    extDeriv F.omega (g x) (fun i => fderiv ℝ g x (v i)) = 0 := by
  have hx := he.self_of_nhds
  obtain ⟨i,hi⟩ := F.pivot hx
  let h := normal i ∘ g
  have hh : ContDiffAt ℝ ⊤ h x := (smooth_normal hi).comp x hd
  have hm : ∀ᶠ y in 𝓝 x, col i (g y) i ≠ 0 :=
    (((continuous_apply i).comp (col i).continuous).continuousAt.comp hd.continuousAt).eventually_ne hi
  have hu : ∀ᶠ y in 𝓝 x, h y ∈ F.cone := he.mono fun _ hy => F.normal_mem hy i
  have hr : ∀ᶠ y in 𝓝 x, h y i = 1 := hm.mono fun _ hy => normal_coord hy
  have hp : project ∘ h =ᶠ[𝓝 x] g := (he.and hm).mono fun _ hy => F.project_normal hy.1 hy.2
  have hn : h x ≠ 0 := by intro hz; have he' := hr.self_of_nhds; simp [hz] at he'
  obtain ⟨j,hj⟩ := F.smooth hc hu.self_of_nhds hn
  have hw : ∀ᶠ y in 𝓝 x, F.edge (h y) j ≠ 0 :=
    ((F.smooth_edge j).continuous.continuousAt.comp hh.continuousAt).eventually_ne hj
  have eqn : (fun y => (F.omega (g y)).compContinuousLinearMap (fderiv ℝ g y)) =ᶠ[𝓝 x]
      (fun y => (F.localForm j (h y)).compContinuousLinearMap (fderiv ℝ h y)) := by
    filter_upwards [hh.eventually (by simp),hu.eventually_nhds,hp.eventually_nhds,hw] with y hy h₁ h₂ h₃
    exact F.pullback hc (hy.differentiableAt (by simp)) h₁ h₂ h₃
  have ha := (F.omega_smooth hc hx).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (F.localForm j) (h x) :=
    (smooth_blade _ _ _ ((F.smooth_coeff hj).restrict_scalars ℝ)).differentiableAt (by simp)
  have eqd := eqn.extDeriv_eq
  rw [extDeriv_pullback ha hd le_top,extDeriv_pullback hb hh le_top] at eqd
  change ((extDeriv F.omega (g x)).compContinuousLinearMap (fderiv ℝ g x)) v = 0
  rw [eqd]
  exact blade_exterior (ContinuousLinearMap.id ℝ (Point n)) (F.localCoeff j) j
    ((F.smooth_coeff hj).differentiableAt (by simp)) _ (F.dependent hc (hh.differentiableAt (by simp)) hu hr v)

theorem closed_pair {X : Type} [TopologicalSpace X] (f : C(X,Ambient n)) (hc : F.clean)
    (hf : ∀ x, f x ∈ F.locus) : Stokes.ClosedPair ∅ f F.omega 0 := by
  refine ⟨fun x => (F.omega_smooth hc (hf x)).of_le le_top,fun _ _ hv => hv.elim,?_,?_⟩
  · intro g x hd he
    have hv : ∀ᶠ y in 𝓝 x, g y ∈ F.locus := he.mono fun _ ⟨z,hz⟩ => hz ▸ hf z
    exact F.closed hc hd hv (frame _)
  · apply Stokes.Agrees.of_eqOn
    simp

end Fiber

end
end SharpPeriods.Cyclic
