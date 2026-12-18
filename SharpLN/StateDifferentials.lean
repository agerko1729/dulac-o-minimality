module

public import SharpLN.StateValues
public import SharpLN.RationalRows

@[expose] public section

/-!
# Contact equations for real and imaginary state entries

The derivative of each entry is obtained by substituting
its polynomial chain rule. Euler derivatives require a
nonzero coordinate denominator on the entire open box.
-/

namespace SharpLN.Presentation

open LN Set Annular Function SmoothSA

set_option autoImplicit false

noncomputable section

variable {B a : ℕ} (U : Rectangle B) (s : Bool) (j : Fin U.length)

def liftParam (a : ℕ) : ChartSpace U a →L[ℝ] (Fin U.dim → ℂ) :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj (paramIndex U a i)))

def denominator (i : Fin U.dim) (z : ChartSpace U a) :=
  if i ∈ U.A.euler then z (paramIndex U a i) else 1

def stateRow (a : ℕ) : RationalRow (a+hidden U) U.dim B where
  pivot := chainIndex U a s j
  src := paramIndex U a
  num i := stateEval U s (U.chain.rule i j)
  den := denominator U
  top i := stateEval_cost U s (U.chain.degree_le i j)
  bottom i := by
    unfold denominator
    split
    · exact BExpr.var _
    · exact BExpr.const _

def stateDefect (z : ChartSpace U a) :=
  z (chainIndex U a s j) - Ordinary.component s (U.entry (project (paramIndex U a) z) j)

variable {z : ChartSpace U a}

theorem liftParam_inside (hz : project (paramIndex U a) z ∈ U.box) : liftParam U a z ∈ U.A.P U.l :=
  U.A.K_subset_P U.chain.enlarged (U.within _ hz)

theorem denominator_nonzero (hz : project (paramIndex U a) z ∈ U.box) (i : Fin U.dim) :
    denominator U i z ≠ 0 := by
  unfold denominator
  split
  · have h := Product.nonzero (liftParam_inside U hz) ‹i ∈ U.A.euler›
    exact fun he => h (by change (z (paramIndex U a i) : ℂ) = 0; simp [he])
  · exact one_ne_zero

theorem stateDefect_smooth (hz : project (paramIndex U a) z ∈ U.box) :
    ContDiffAt ℝ 1 (stateDefect U s j) z := by
  have h := (U.chain.contDiffAt 1 (liftParam_inside U hz)).restrict_scalars ℝ
  have hs := (contDiffAt_pi.mp h j).comp z (liftParam U a).contDiff.contDiffAt
  exact (contDiff_apply ℝ (fun _ : Fin (a+hidden U) => ℝ) _).contDiffAt.sub
    ((Ordinary.component s).contDiff.contDiffAt.comp z hs)

private theorem component_div_mul (s : Bool) (t : ℂ) (a b : ℝ) :
    Ordinary.component s (t / (a : ℂ) * (b : ℂ)) = Ordinary.component s t / a * b := by
  have he : t / (a : ℂ) * (b : ℂ) = (a⁻¹*b) • t := by
    rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [he,map_smul,smul_eq_mul,div_eq_mul_inv]
  ring

theorem stateDefect_deriv (hz : project (paramIndex U a) z ∈ U.box) :
    fderiv ℝ (stateDefect U s j) z = (stateRow U s j a).map (resetState U z) := by
  let p := liftParam U a
  let L := Ordinary.component s
  have h := (U.chain.hasFDerivAt_entry j (liftParam_inside U hz)).restrictScalars ℝ
  have hd := (ContinuousLinearMap.proj (chainIndex U a s j) : ChartSpace U a →L[ℝ] ℝ).hasFDerivAt.sub
    (L.hasFDerivAt.comp z (h.comp z p.hasFDerivAt))
  change HasFDerivAt (stateDefect U s j) _ z at hd
  ext v
  rw [hd.fderiv,RationalRow.map_apply]
  change v _ - L (U.chain.entryDeriv j (p z) (p v)) = v _ - _
  congr 1
  simp only [Chain.entryDeriv,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (if i ∈ U.A.euler then p z i else 1) = (denominator U i (resetState U z) : ℂ) := by
    unfold denominator
    rw [resetState_param]
    split
    · rfl
    · simp
  rw [he]
  change L (_ / _ * (v (paramIndex U a i) : ℂ)) =
    stateEval U s (U.chain.rule i j) (resetState U z) / _ * _
  rw [resetState,stateEval_point]
  exact component_div_mul s _ _ _

end

end SharpLN.Presentation
