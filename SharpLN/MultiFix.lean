module

public import SharpLN.MultiLines
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Cardinality

@[expose] public section

/-!
# Making a prescribed zero regular

Subtract a small scalar multiple of the centered coordinate.
The finite set of eigenvalues contains all forbidden scalars.
-/

namespace SharpLN.Annular.Multiplicity

open Set Filter Function Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : V ι → V ι}

private def fixAt (x : V ι) (a : ℂ) : Param ι :=
  (-a • x,fun i j => if i=j then -a else 0)

private theorem fix_lin (x : V ι) (a : ℂ) (y : V ι) : lin (fixAt x a).2 y = -a • y := by
  ext j
  simp [lin_apply,fixAt,Finset.sum_apply,mul_ite,mul_comm]

theorem fix_regular {x : V ι} (hf : DifferentiableAt ℂ F x) (hz : F x = 0)
    {U : Set (Param ι)} (hU : U ∈ 𝓝 0) :
    ∃ p ∈ U, shift F p x = 0 ∧ Injective (fderiv ℂ (shift F p) x) := by
  have hc : Continuous (fixAt x) := by
    refine (continuous_id.neg.smul continuous_const).prodMk (continuous_pi fun i =>
      continuous_pi fun j => ?_)
    by_cases h : i=j <;> simp [h] <;> fun_prop
  have h₀ : fixAt x 0 = 0 := by ext <;> simp [fixAt]
  have hn : (fixAt x) ⁻¹' U ∈ 𝓝 0 := hc.continuousAt.preimage_mem_nhds (by rwa [h₀])
  let D : Module.End ℂ (V ι) := (fderiv ℂ F x).toLinearMap
  have hd := D.finite_hasEigenvalue.countable.dense_compl ℂ
  obtain ⟨a,ha,hb⟩ := mem_closure_iff_nhds.mp (hd 0) _ hn
  refine ⟨fixAt x a,ha,?_,?_⟩
  · rw [shift,hz,zero_add,fix_lin]
    exact sub_self _
  · rw [(shift_deriv _ hf).fderiv]
    by_contra h
    obtain ⟨j,v,hv,he⟩ := pivot _ h
    change D v + lin (fixAt x a).2 v = 0 at he
    rw [fix_lin,neg_smul,← sub_eq_add_neg,sub_eq_zero] at he
    apply hb
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    exact ⟨Module.End.mem_eigenspace_iff.mpr he,fun h => one_ne_zero (hv.symm.trans (congrFun h j))⟩

end
end SharpLN.Annular.Multiplicity
