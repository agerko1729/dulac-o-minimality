module

public import SharpLN.LogNoetherian
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-!
# Conjugating both argument and value of a complex power series

This preserves complex analyticity. We conjugate each input of
each multilinear coefficient and then conjugate the output.
The new series converges on at least the old radius.
-/

namespace SharpLN.LN

set_option autoImplicit false

noncomputable section

variable {n k : ℕ}

theorem star_update {α ι : Type*} [DecidableEq ι] [Star α] (v : ι → α) (i : ι) (x : α) :
    star (Function.update v i x) = Function.update (star v) i (star x) := by
  funext j
  by_cases h : j = i <;> simp [h]

private def mirrored (p : ContinuousMultilinearMap ℂ (fun _ : Fin k => Space n) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Space n) ℂ where
  toFun v := star (p (star v))
  map_update_add' v i x y := by
    rw [star_update,star_update,star_update,star_add,p.map_update_add,star_add]
  map_update_smul' v i t x := by
    rw [star_update,star_update,star_smul,p.map_update_smul,star_smul,star_star]
  cont := continuous_star.comp (p.cont.comp continuous_star)

private theorem mirror_bound (p : ContinuousMultilinearMap ℂ (fun _ : Fin k => Space n) ℂ) :
    ‖mirrored p‖ ≤ ‖p‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  change ‖star (p (star v))‖ ≤ _
  simpa only [norm_star,Pi.star_apply] using p.le_opNorm (star v)

theorem analytic_mirror {f : Space n → ℂ} {z : Space n} (h : AnalyticAt ℂ f (star z)) :
    AnalyticAt ℂ (star ∘ f ∘ star) z := by
  obtain ⟨p,r,h⟩ := h
  let q : FormalMultilinearSeries ℂ (Space n) ℂ := fun k => mirrored (p k)
  have hr : p.radius ≤ q.radius := FormalMultilinearSeries.radius_le_of_le fun k => mirror_bound (p k)
  refine ⟨q,r,h.r_le.trans hr,h.r_pos,?_⟩
  intro y hy
  have hy' : star y ∈ Metric.eball 0 r := by
    simpa [Metric.mem_eball,edist_dist,dist_zero_right] using hy
  change HasSum (fun k : ℕ => star (p k fun _ => star y)) (star (f (star (z + y))))
  rw [star_add]
  exact (h.hasSum hy').star

end

end SharpLN.LN
