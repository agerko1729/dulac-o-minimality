module

public import SharpLN.RayPerturbation
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Regularity along the entire inverse real axis

Parametrize a singular Jacobian by a kernel vector normalized
to have one coordinate 1. Store it in place of the corresponding
matrix column, which can then be recovered from the kernel equation.
One free *complex* scalar remains. The condition on the target axis
uses only a *real* scalar. Thus bad affine parameters are covered
by differentiable images of finitely many real hyperplanes.
-/

namespace SharpLN.Annular.Ray

open Set Function Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : V ι → V ι} {U : Set (V ι)}

omit [DecidableEq ι] in
/-- A kernel vector for a singular complex differential, normalized at one index. -/
theorem pivot (D : V ι →L[ℂ] V ι) (h : ¬Injective D) :
    ∃ j v, v j = 1 ∧ D v = 0 := by
  have hn : ¬∀ v, D v = 0 → v = 0 :=
    fun ha => h (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ha))
  push Not at hn
  obtain ⟨v, hv, hn⟩ := hn
  have hj : ∃ j, v j ≠ 0 := by
    by_contra! he
    exact hn (funext he)
  obtain ⟨j, hj⟩ := hj
  exact ⟨j, (v j)⁻¹ • v, by simp [hj], by simp [hv]⟩

private def dir (j : ι) (p : Param ι) : V ι :=
  update (p.2 j) j 1

private def solve (F : V ι → V ι) (j : ι) (p : Param ι) : Mat ι :=
  update p.2 j (-fderiv ℂ F p.1 (dir j p) - ∑ k ∈ Finset.univ.erase j, dir j p k • p.2 k)

private def bad (F : V ι → V ι) (i j : ι) (p : Param ι) : Param ι :=
  (F p.1 + lin (solve F j p) p.1 - Pi.single i (p.2 j j), solve F j p)

private theorem bad_diff (i j : ι) {p : Param ι} (hf : ContDiffAt ℂ 2 F p.1) :
    DifferentiableAt ℝ (bad F i j) p := by
  have h : ContDiffAt ℂ 1 F p.1 := hf.of_le (by norm_num)
  have hd : ContDiffAt ℂ 1 (fderiv ℂ F) p.1 := hf.fderiv_right (by norm_num)
  have hv : ContDiffAt ℂ 1 (dir j) p := by
    apply contDiffAt_pi.mpr
    intro k
    by_cases he : k = j <;> simp [dir, he] <;> fun_prop
  have hD : ContDiffAt ℂ 1 (fun q : Param ι => fderiv ℂ F q.1 (dir j q)) p :=
    (hd.comp p contDiffAt_fst).clm_apply hv
  have hs : ContDiffAt ℂ 1 (solve F j) p := by
    apply contDiffAt_pi.mpr
    intro k
    by_cases he : k = j
    · subst k
      simp only [solve, update_self]
      fun_prop
    · simp only [solve, update_of_ne he]
      fun_prop
  have ht : ContDiffAt ℂ 1 (fun q : Param ι => (Pi.single i (q.2 j j) : V ι)) p := by
    apply contDiffAt_pi.mpr
    intro k
    by_cases he : k = i <;> simp [he] <;> fun_prop
  have hb : ContDiffAt ℂ 1 (bad F i j) p := by
    unfold bad
    simp only [lin_apply]
    fun_prop
  exact (hb.differentiableAt one_ne_zero).restrictScalars ℝ

private def plane (j : ι) : Submodule ℝ (Param ι) where
  carrier := {p | (p.2 j j).im = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by simpa using congrArg₂ (· + ·) hp hq
  smul_mem' a p hp := by simpa using congrArg (a * ·) hp

omit [DecidableEq ι] in
private theorem plane_null (j : ι) : Measure.addHaar (plane j : Set (Param ι)) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have hm : (0, fun _ _ => Complex.I) ∈ plane j := by rw [h]; simp
  exact one_ne_zero hm

private theorem solve_eq (j : ι) (x : V ι) (M : Mat ι) (v : V ι) (t : ℂ)
    (hv : v j = 1) (he : (fderiv ℂ F x + lin M) v = 0) :
    solve F j (x, update M j (update v j t)) = M := by
  have hd : dir j (x, update M j (update v j t)) = v := by
    simp [dir, ← hv]
  have hc : -fderiv ℂ F x v - ∑ k ∈ Finset.univ.erase j, v k • M k = M j := by
    rw [add_apply, lin_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), hv, one_smul] at he
    rw [sub_eq_iff_eq_add, add_comm]
    exact (eq_neg_of_add_eq_zero_right he).symm
  have hs : (∑ k ∈ Finset.univ.erase j, v k • update M j (update v j t) k) =
      ∑ k ∈ Finset.univ.erase j, v k • M k :=
    Finset.sum_congr rfl fun k hk => by rw [update_of_ne (Finset.mem_erase.mp hk).1]
  simp only [solve, hd, hs, hc]
  simp

/-- Almost every affine perturbation has nonsingular derivative at
every point of the inverse real axis, including level zero. -/
theorem regular_axis (i : ι) (hf : ∀ x ∈ U, ContDiffAt ℂ 2 F x) :
    ∀ᵐ p : Param ι ∂Measure.addHaar,
      ∀ x ∈ trace (shift F p) i U, Injective (fderiv ℂ (shift F p) x) := by
  let C (j : ι) := {q : Param ι | q.1 ∈ U ∧ q ∈ plane j}
  have hh (j : ι) : ∀ᵐ p : Param ι ∂Measure.addHaar, p ∉ bad F i j '' C j := by
    have hn : Measure.addHaar (C j) = 0 :=
      measure_mono_null (fun _ h => h.2) (plane_null j)
    have hd : DifferentiableOn ℝ (bad F i j) (C j) :=
      fun q hq => (bad_diff i j (hf _ hq.1)).differentiableWithinAt
    have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar hd hn
    simpa only [ae_iff, not_not, ofPred_mem_eq] using this
  filter_upwards [eventually_all.mpr hh] with p hp x hx
  rw [(shift_deriv p ((hf _ hx.1).differentiableAt (by norm_num))).fderiv]
  by_contra hn
  obtain ⟨j, v, hv, he⟩ := pivot _ hn
  let t := (shift F p x i).re
  let q : Param ι := (x, update p.2 j (update v j (t : ℂ)))
  have hq : q ∈ C j := ⟨hx.1, by simp [q, plane]⟩
  have hs : solve F j q = p.2 := solve_eq j x p.2 v t hv he
  apply hp j
  refine ⟨q, hq, Prod.ext ?_ hs⟩
  simp only [bad, hs, q, update_self]
  change F x + lin p.2 x - line i t = p.1
  rw [← hx.2, shift, sub_sub_cancel]

end

end SharpLN.Annular.Ray
