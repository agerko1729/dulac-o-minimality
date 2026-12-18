module
public import PuiseuxFrame
public import PuiseuxResonate

@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Puiseux.Test
open Hilbert16.Projection
set_option autoImplicit false

variable {I : Type} {U : Generic I} (C : Clock U) {b : ℝ → ℝ} {σ : ℝ}

abbrev distTo := distanceTo (side C) ordinate

theorem absolute (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (hs : σ = 1 ∨ σ = -1)
    (hp : ∀ᶠ z in (U.filter : Filter _), 0 < distTo C b σ z) :
    ∀ᶠ z in U.tested, 0 < distTo C b σ z ∧
      |(frame C hc hb 0).z z| = distTo C b σ z := by
  let D := frame C hc hb 0
  have h (z) : σ * D.z z = distTo C b σ z := by
    simp [D,frame,Speissegger.Terminal.State.z,distTo,distanceTo,side,ordinate]
  have ht := (Track.const U 0).lift_lt (((Track.const U σ).mul D.track).congr
    (.of_forall h)) hp
  filter_upwards [ht] with z hz
  refine ⟨hz,?_⟩
  rw [← abs_of_pos hz,← h,abs_mul]
  have ha : |σ| = 1 := by rcases hs with e|e <;> simp [e]
  rw [ha,one_mul]

theorem tracked_mono (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (hs : σ = 1 ∨ σ = -1)
    (hp : ∀ᶠ z in (U.filter : Filter _), 0 < distTo C b σ z) (r s : ℚ) :
    Track U (mono (side C) (distTo C b σ) r s) := by
  refine ((powers C r).mul ((frame C hc hb 0).track_power s)).congr ?_
  filter_upwards [absolute C hc hb hs hp] with z hz
  simp only [mono,H,Pi.mul_apply,hz.2]

theorem profile (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (hs : σ = 1 ∨ σ = -1)
    (hp : ∀ᶠ z in (U.filter : Filter _), 0 < distTo C b σ z) (γ : ℚ) :
    ∀ᶠ z in U.tested, ∀ r s : ℚ, mono (side C) (distTo C b σ) r s z =
      Real.exp (((r+γ*s : ℚ):ℝ)*C.log z + (s:ℝ)*(frame C hc hb γ).v z) := by
  let D := frame C hc hb γ
  filter_upwards [absolute C hc hb hs hp, U.from_base.eventually C.positive] with z hz hx
  change 0 < side C z at hx
  have h : |D.z z| = distTo C b σ z / H γ (side C z) := by
    rw [← hz.2]
    change |(ordinate z - b (side C z)) / H γ (side C z)| =
      |(ordinate z - b (side C z)) / H 0 (side C z)| / H γ (side C z)
    rw [H_zero,div_one,abs_div,abs_of_pos (H_pos hx γ)]
  have hd : D.v z = Real.log (distTo C b σ z) - (γ:ℝ) * Real.log (side C z) := by
    rw [Speissegger.Terminal.State.v,← Real.log_abs,h,Real.log_div hz.1.ne' (H_ne hx γ),H,Real.log_rpow hx]
  intro r s
  rw [mono,H,H,Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hz.1,← Real.exp_add,hd]
  apply congrArg Real.exp
  change _ = ((r+γ*s : ℚ):ℝ)*Real.log (side C z) + _
  push_cast
  ring

end Speissegger.Puiseux.Test
