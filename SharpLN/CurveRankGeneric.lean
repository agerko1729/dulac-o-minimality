module

public import SharpLN.CurveDirections
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Generic rank along the omitted-row curve

Store two independent kernel directions in place of two matrix
columns. Of the four freed complex entries, three specify the
distinguished target value and its two directional derivatives.
The last is zero. The bad parameters are covered by differentiable
images of finitely many proper subspaces.
-/

namespace SharpLN.Annular.CurveRank

open Set Function Filter MeasureTheory Ray
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : V ι → V ι} {U : Set (V ι)}

private def dir (j k : ι) (p : Param ι) : V ι :=
  update (update (p.2 j) k 0) j 1

private def col (F : V ι → V ι) (i j k : ι) (p : Param ι) : V ι :=
  Pi.single i (p.2 j j) - fderiv ℂ F p.1 (dir j k p) -
    ∑ t ∈ Finset.univ.erase j, dir j k p t • p.2 t

private def solve (F : V ι → V ι) (i j k : ι) (p : Param ι) : Mat ι :=
  update (update p.2 k (col F i k j p)) j (col F i j k p)

private def bad (F : V ι → V ι) (i j k : ι) (p : Param ι) : Param ι :=
  (F p.1 + lin (solve F i j k p) p.1 - Pi.single i (p.2 j k), solve F i j k p)

private theorem bad_diff (i j k : ι) {p : Param ι} (hf : ContDiffAt ℂ 2 F p.1) :
    DifferentiableAt ℝ (bad F i j k) p := by
  have h : ContDiffAt ℂ 1 F p.1 := hf.of_le (by norm_num)
  have hd : ContDiffAt ℂ 1 (fderiv ℂ F) p.1 := hf.fderiv_right (by norm_num)
  have ht (u v : ι) : ContDiffAt ℂ 1 (fun q : Param ι => (Pi.single i (q.2 u v) : V ι)) p := by
    apply contDiffAt_pi.mpr
    intro t
    by_cases he : t = i <;> simp [he] <;> fun_prop
  have hc (u v : ι) : ContDiffAt ℂ 1 (col F i u v) p := by
    have hv : ContDiffAt ℂ 1 (dir u v) p := by
      apply contDiffAt_pi.mpr
      intro t
      unfold dir
      simp only [update_apply]
      split <;> (try split) <;> fun_prop
    have hD : ContDiffAt ℂ 1 (fun q : Param ι => fderiv ℂ F q.1 (dir u v q)) p :=
      (hd.comp p contDiffAt_fst).clm_apply hv
    unfold col
    fun_prop
  have hs : ContDiffAt ℂ 1 (solve F i j k) p := by
    apply contDiffAt_pi.mpr
    intro t
    unfold solve
    simp only [update_apply]
    split <;> (try split) <;> fun_prop
  have hb : ContDiffAt ℂ 1 (bad F i j k) p := by
    unfold bad
    simp only [lin_apply]
    fun_prop
  exact (hb.differentiableAt one_ne_zero).restrictScalars ℝ

private def plane (j k : ι) : Submodule ℝ (Param ι) where
  carrier := {p | p.2 k j = 0}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by simpa using congrArg₂ (· + ·) hp hq
  smul_mem' a p hp := by simpa using congrArg (a • ·) hp

omit [DecidableEq ι] in
private theorem plane_null (j k : ι) : Measure.addHaar (plane j k : Set (Param ι)) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have hm : (0, fun _ _ => (1 : ℂ)) ∈ plane j k := by rw [h]; simp
  exact one_ne_zero hm

private theorem col_eq (i j k : ι) (p : Param ι) (M : Mat ι) (v : V ι) (s : ℂ)
    (hd : dir j k p = v) (hs : p.2 j j = s)
    (hu : ∀ t, t ≠ j → t ≠ k → p.2 t = M t)
    (hv : v j = 1) (hv' : v k = 0) (he : (fderiv ℂ F p.1 + lin M) v = Pi.single i s) :
    col F i j k p = M j := by
  have hh : (∑ t ∈ Finset.univ.erase j, v t • p.2 t) =
      ∑ t ∈ Finset.univ.erase j, v t • M t := by
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t = k
    · simp [h, hv']
    · rw [hu t (Finset.mem_erase.mp ht).1 h]
  rw [col, hd, hs, hh, ← he, add_apply, lin_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    hv, one_smul, add_sub_cancel_left, add_sub_cancel_left]

theorem generic (i : ι) (hf : ∀ x ∈ U, ContDiffAt ℂ 2 F x) :
    ∀ᵐ p : Param ι ∂Measure.addHaar, ∀ x ∈ U,
      (∀ j ≠ i, shift F p x j = 0) → Regular (fderiv ℂ (shift F p) x) i := by
  let C (j k : ι) := {q : Param ι | q.1 ∈ U ∧ q ∈ plane j k}
  have hh (j k : ι) : ∀ᵐ p : Param ι ∂Measure.addHaar, p ∉ bad F i j k '' C j k := by
    have hn : Measure.addHaar (C j k) = 0 :=
      measure_mono_null (fun _ h => h.2) (plane_null j k)
    have hd : DifferentiableOn ℝ (bad F i j k) (C j k) :=
      fun q hq => (bad_diff i j k (hf _ hq.1)).differentiableWithinAt
    have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar hd hn
    simpa only [ae_iff, not_not, ofPred_mem_eq] using this
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (hh j)] with p hp x hx hs
  rw [(shift_deriv p ((hf _ hx).differentiableAt (by norm_num))).fderiv]
  by_contra hn
  obtain ⟨j, k, v, w, s, t, hjk, hv, hv', hD, hw, hw', hE⟩ := directions _ i hn
  let z := shift F p x i
  let q : Param ι := (x, update (update p.2 k (update w k t)) j (update (update v k z) j s))
  have hq : q ∈ C j k := ⟨hx, by simp [q, plane, hjk, hjk.symm, hw']⟩
  have hq₁ : dir j k q = v := by
    funext u
    by_cases h : u = j
    · simp [h, dir, hv]
    by_cases h' : u = k <;> simp [dir, q, h, h', hjk.symm, hv']
  have hq₂ : dir k j q = w := by
    funext u
    by_cases h : u = k
    · simp [h, dir, hw]
    by_cases h' : u = j <;> simp [dir, q, h, h', hjk, hjk.symm, hw']
  have hq' (u : ι) (hj : u ≠ j) (hk : u ≠ k) : q.2 u = p.2 u := by simp [q, hj, hk]
  have hc := col_eq (F := F) i j k q p.2 v s hq₁ (by simp [q]) hq' hv hv' hD
  have hc' := col_eq (F := F) i k j q p.2 w t hq₂ (by simp [q, hjk.symm])
    (fun u hk hj => hq' u hj hk) hw hw' hE
  have he : solve F i j k q = p.2 := by
    rw [solve, hc, hc']
    funext u
    by_cases h : u = j
    · simp [h]
    by_cases h' : u = k
    · simp [h', hjk.symm]
    simp [h, h', hq' u h h']
  apply hp j k
  refine ⟨q, hq, Prod.ext ?_ he⟩
  simp only [bad, he, q, update_self, update_of_ne hjk.symm]
  change F x + lin p.2 x - Pi.single i (shift F p x i) = p.1
  rw [← on_axis i _ hs, shift, sub_sub_cancel]

end
end SharpLN.Annular.CurveRank
