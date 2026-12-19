module

public import PeriodGeometry.MatrixExp
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The indicial equation

A nonzero holomorphic vector solving a shifted Euler system
has a first nonvanishing coefficient. Its order, minus the
scalar shift, is an eigenvalue of the boundary residue.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric Matrix Module
open scoped Topology

namespace SharpPeriods.Exponential

variable {l : ℕ}

private theorem pow_rule (n : ℕ) (z : ℂ) {g : ℂ → ℂ} (hg : DifferentiableAt ℂ g z) :
    z * deriv (fun u => u^n * g u) z = z^n * (n*g z + z*deriv g z) := by
  have h := (hasDerivAt_pow n z).fun_mul hg.hasDerivAt
  rw [h.deriv]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,pow_succ]; ring

theorem indicial {A : ℂ → Mat l} {f : ℂ → Fin l → ℂ} {d : ℂ}
    (hA : ∀ a b, AnalyticAt ℂ (fun z => A z a b) 0)
    (hf : AnalyticAt ℂ f 0) (hn : ¬ ∀ᶠ z in 𝓝 0, f z = 0)
    (hr : ∀ᶠ z in 𝓝 0, ∀ a, z * deriv (fun u => f u a) z = (A z *ᵥ f z) a + d*f z a) :
    ∃ n : ℕ, (endo (A 0)).HasEigenvalue ((n : ℂ)-d) := by
  obtain ⟨n,g,hg,h0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero] at he
  have ha (a : Fin l) : AnalyticAt ℂ (fun z => g z a) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) a : (Fin l → ℂ) →L[ℂ] ℂ).analyticAt _).comp hg
  have hh (a : Fin l) : (n : ℂ)*g 0 a = (A 0 *ᵥ g 0) a + d*g 0 a := by
    let u := fun z : ℂ => (n : ℂ)*g z a + z*deriv (fun z => g z a) z
    let v := fun z : ℂ => (A z *ᵥ g z) a + d*g z a
    have hu : AnalyticAt ℂ u 0 := (analyticAt_const.mul (ha a)).add (analyticAt_id.mul (ha a).deriv)
    have hv : AnalyticAt ℂ v 0 := by
      have h : AnalyticAt ℂ (fun z => (A z *ᵥ g z) a) 0 := by
        simp only [mulVec,dotProduct]
        exact Finset.analyticAt_fun_sum _ fun b _ => (hA a b).mul (ha b)
      exact h.add (analyticAt_const.mul (ha a))
    have hfg : (fun z => f z a) =ᶠ[𝓝 0] (fun z => z^n*g z a) := he.mono fun _ h => congrFun h a
    have hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), u z = v z := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hr,he,hfg.deriv,(isOpen_analyticAt ℂ _).mem_nhds (ha a)] with z hr he hd hga hz
      have hx := hr a
      rw [hd,pow_rule n z hga.differentiableAt,he,mulVec_smul,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul] at hx
      apply mul_left_cancel₀ (pow_ne_zero n (show z ≠ 0 from hz))
      unfold u v
      rw [hx]
      ring
    have hi := ((hu.frequently_eq_iff_eventually_eq hv).mp hp.frequently).self_of_nhds
    simpa [u,v] using hi
  have hm : g 0 ∈ (endo (A 0)).eigenspace ((n : ℂ)-d) := by
    apply End.mem_eigenspace_iff.mpr
    funext a
    change (A 0 *ᵥ g 0) a = ((n : ℂ)-d)*g 0 a
    rw [sub_mul,hh a,add_sub_cancel_right]
  refine ⟨n,fun h => ?_⟩
  change (endo (A 0)).eigenspace ((n : ℂ)-d) = ⊥ at h
  rw [h] at hm
  exact h0 hm

end SharpPeriods.Exponential