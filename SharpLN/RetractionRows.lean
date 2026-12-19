module

public import SharpLN.RationalRows
public import SharpLN.ContactModels
public import SharpLN.ChartBlocks

@[expose] public section

/-!
# Differential errors from state retraction

When the exact differential is the model row evaluated
at corrected states, the local Lipschitz bound on the row
turns the displacement into a residual estimate.
-/

namespace SharpLN.Presentation

open LN Filtration Set SmoothSA Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m k d : ℕ} {W : Set (RealSpace m)}
  {g : RealSpace m → RealSpace m} {f : RealSpace m → ℝ}

def RationalRow.contact (q : RationalRow m k d) (p : RealSpace m → RealSpace m)
    (h : ∀ x ∈ W, ∀ i, q.den i x ≠ 0)
    (hf : ∀ x ∈ W, ContDiffAt ℝ 1 f x) (hp : ∀ x ∈ W, ContinuousAt p x)
    (hd : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, fderiv ℝ f y = q.map (p y))
    (hm : ∀ x, ‖p x - x‖ ≤ ‖g x‖) : ContactRow W g f (k+d+1) where
  row := q.map
  test := q.cleared
  pol := q.budget
  ker x hx := q.ker (h x hx)
  smooth := hf
  cont x hx := (q.smooth (h x hx)).continuousAt
  error x hx hz := by
    have hpx : p x = x := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [hz] using hm x))
    obtain ⟨M,V,hV,hl⟩ := (q.smooth (h x hx)).exists_lipschitzOnWith
    have hM : (0 : ℝ) ≤ M := M.property
    have ht : Tendsto p (𝓝 x) (𝓝 x) := by simpa only [hpx] using (hp x hx).tendsto
    refine ⟨M,hM,?_⟩
    filter_upwards [hd x hx,hV,ht.eventually hV] with y hy hy' hy''
    rw [hy]
    have hh := hl.dist_le_mul _ hy'' _ hy'
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hm y) hM)

private def expResidual (z : RealSpace 2) := z 1 - Real.exp (z 0)

private def expReset (z : RealSpace 2) : RealSpace 2 := ![z 0,Real.exp (z 0)]

private def expModelRow : RationalRow 2 1 1 :=
  ⟨1,fun _ => 0,fun _ x => x 1,fun _ _ => 1,fun _ => BExpr.var 1,fun _ => BExpr.const 1⟩

private theorem expDeriv (z : RealSpace 2) : fderiv ℝ expResidual z = expModelRow.map (expReset z) := by
  let p (i : Fin 2) : RealSpace 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd := ((p 1).hasFDerivAt (x := z)).sub (p 0).hasFDerivAt.exp
  change HasFDerivAt expResidual _ z at hd
  rw [hd.fderiv]
  simp [RationalRow.map,expModelRow,expReset,p]

theorem exp_model : Nonempty (ContactModel univ expGraph 3) := by
  let g (z : RealSpace 2) (_ : Fin 2) := expResidual z
  have h : ∀ x, ‖expReset x - x‖ ≤ ‖g x‖ := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => ?_)
    fin_cases j
    · simp [expReset]
    · change ‖Real.exp (x 0) - x 1‖ ≤ ‖g x‖
      rw [norm_sub_rev]
      exact norm_le_pi_norm (g x) 0
  have hc : Continuous expReset := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply _
    · exact Real.continuous_exp.comp (continuous_apply _)
  have hf : ContDiff ℝ 1 expResidual := by unfold expResidual; fun_prop
  let c : ContactRow univ g expResidual 3 := expModelRow.contact expReset (fun _ _ _ => one_ne_zero)
    (fun _ _ => hf.contDiffAt) (fun _ _ => hc.continuousAt) (fun _ _ => Eventually.of_forall expDeriv) h
  refine ⟨⟨g,?_,fun _ => c⟩⟩
  intro x _
  exact ⟨fun h => funext fun _ => sub_eq_zero.mpr h,fun h => sub_eq_zero.mp (congrFun h 0)⟩

end

end SharpLN.Presentation
