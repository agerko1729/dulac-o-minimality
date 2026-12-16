module

public import DulacOmin.IndexDisk
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Filling a nonvanishing boundary loop with zero index

The angular lift descends to the circle. Extend the angle and the
logarithm of the length by mathlib's Tietze extension theorem, then
glue to the given field on the outside. This is the disk step in the
index sum formula.
-/

noncomputable section
open Set Filter Topology Function Dulac
namespace DulacOmin.Index

private theorem factor_phase {θ : ℝ → ℝ} (hθ : Continuous θ) (hp : Periodic θ 1) :
    ∃ g : Circle → ℝ, Continuous g ∧ ∀ t, g (phase t) = θ t := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have hc : Continuous hp.lift := continuous_coinduced_dom.mpr hθ
  refine ⟨hp.lift ∘ e.symm, hc.comp e.symm.continuous, fun t => ?_⟩
  have he : e (t : AddCircle (1 : ℝ)) = phase t := by
    rw [show e = AddCircle.homeomorphCircle one_ne_zero from rfl,
      AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rfl
  rw [← he, comp_apply, e.symm_apply_apply]
  rfl

variable {x : Plane} {r : ℝ} {W : Plane → ℂ}

private theorem circlePoint_embedding (hr : 0 < r) : IsClosedEmbedding (circlePoint x r) := by
  have hc : Continuous (circlePoint x r) := continuous_const.add
    (vec.symm.continuous.comp (continuous_subtype_val.const_smul r))
  apply hc.isClosedEmbedding
  intro y z h
  exact Subtype.ext (smul_right_injective ℂ hr.ne' (vec.symm.injective (add_left_cancel h)))

/-- A zero-index field on the circle has a nonvanishing continuation
across the disk preserving the entire exterior. -/
theorem fill_disk (hr : 0 < r) (hc : Continuous W) (hl : Loop (fun t => W (diskPoint x r t)))
    (h₀ : turn (fun t => W (diskPoint x r t)) = 0) :
    ∃ g : Plane → ℂ, Continuous g ∧ (∀ y, ‖vec (y - x)‖ < r → g y ≠ 0) ∧
      (∀ y, r ≤ ‖vec (y - x)‖ → g y = W y) := by
  obtain ⟨θ, hθ, he, hp⟩ := hl.lift
  have hper : Periodic θ 1 := fun t => by simpa [h₀] using hp t
  obtain ⟨φ, hφ, hφ'⟩ := factor_phase hθ hper
  have hb := circlePoint_embedding (x := x) hr
  obtain ⟨a, ha⟩ := ContinuousMap.exists_extension' hb ⟨φ, hφ⟩
  have hM : Continuous (fun z => Real.log ‖W (circlePoint x r z)‖) := by
    apply (hc.comp hb.continuous).norm.log
    rintro z
    obtain ⟨t, rfl⟩ := phase_surjective z
    exact norm_ne_zero_iff.mpr (hl.nz t)
  obtain ⟨m, hm⟩ := ContinuousMap.exists_extension' hb ⟨_, hM⟩
  let u := fun y => (Real.exp (m y) : ℂ) * (Circle.exp (a y) : ℂ)
  have hu : Continuous u := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    m.continuous)).mul (continuous_subtype_val.comp (Circle.exp.continuous.comp a.continuous))
  have heq (y) (hy : ‖vec (y - x)‖ = r) : u y = W y := by
    obtain ⟨t, rfl⟩ := diskPoint_covers hr hy
    have ha' : a (diskPoint x r t) = θ t := (congrFun ha (phase t)).trans (hφ' t)
    have hm' : m (diskPoint x r t) = Real.log ‖W (diskPoint x r t)‖ := congrFun hm (phase t)
    dsimp only [u]
    rw [ha', hm', he, Real.exp_log (norm_pos_iff.mpr (hl.nz t)), dir,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hl.nz t)))]
  let g := fun y => if ‖vec (y - x)‖ < r then u y else W y
  refine ⟨g, ?_, ?_, ?_⟩
  · apply Continuous.if _ hu hc
    intro y hy
    exact heq y (frontier_lt_subset_eq (vec.continuous.comp (continuous_id.sub continuous_const)).norm
      continuous_const hy)
  · intro y hy
    simp only [g, ite_eq_left hy]
    simp [u]
  intro y hy
  exact ite_eq_right (not_lt.mpr hy)

end DulacOmin.Index
