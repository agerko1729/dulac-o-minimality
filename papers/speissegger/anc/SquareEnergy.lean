module
public import SquareStatement
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

theorem fp {x : ℝ} (h : x ∈ Ioo 0 1) : 0 < f x :=
  mul_pos h.1 (sub_pos.mpr h.2)

theorem fdb {η : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt η v t) :
    HasDerivAt (fun s => f (η s)) ((1-2*η t)*v) t := by
  exact (h.mul ((hasDerivAt_const t (1:ℝ)).sub h)).congr_deriv (by dsimp; ring)

theorem energy {η : ℝ → Plane} {v : Plane} {t : ℝ} (h : HasDerivAt η v t) :
    HasDerivAt (H ∘ η) ((gradient (η t)).1 * v.1 + (gradient (η t)).2 * v.2) t := by
  have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  exact ((fdb hx).mul (fdb hy)).congr_deriv (by dsimp [gradient]; ring)

theorem velocity_pos {u b : ℝ} (hu : 0 < u) (hb : b < 1/2)
    {z : Plane} (hz : z ∈ Icc u b ×ˢ Icc u b) : 0 < (velocity z).1 ∧ (velocity z).2 < 0 := by
  rcases hz with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  exact ⟨mul_pos (fp ⟨hu.trans_le h₁,by linarith⟩) (by linarith),
    neg_neg_of_pos (mul_pos (by linarith) (fp ⟨hu.trans_le h₃,by linarith⟩))⟩

theorem shifted_miss {a b u : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/2)) (ha : a ∈ Ioo u b) :
    NoHit (shifted a) b u := by
  intro T η hp hd hi hf
  let v := fun t : ℝ => ((η t).1-a,(η t).2)
  have hc : ContinuousOn (fun t => (η t).1) (Icc 0 T) := fun t ht =>
    (hd t ht).continuousAt.fst.continuousWithinAt
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp.le hc
    (show a ∈ Icc (η 0).1 (η T).1 from ⟨by rw [hi]; exact ha.1.le,by rw [hf]; exact ha.2.le⟩)
  change (η t).1 = a at he
  have hz (s) (hs : s ∈ Icc 0 T) : HasDerivAt (H ∘ v) 0 s := by
    have h := hd s hs
    have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
    have hv : HasDerivAt v (velocity (v s)) s := (hx.sub_const a).prodMk hy
    exact (energy hv).congr_deriv (by dsimp [velocity]; ring)
  have eq := constant_of_has_deriv_right_zero
    (show ContinuousOn (H ∘ v) (Icc 0 T) from fun s hs => (hz s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hz s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  have neg : H (v 0) < 0 := by
    dsimp only [v,H]
    rw [hi]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha.1) (by linarith [ha.1]))
      (fp ⟨hb.1,by linarith [hb.2]⟩)
  have zero : H (v t) = 0 := by simp [v,H,he,f]
  exact neg.ne (eq.symm.trans zero)

end Speissegger.Square
