module

public import SharpLN.FlagLayers
public import SharpLN.CutWords

@[expose] public section

/-!
# Orthogonal angle bounds under an additional ray

Separation on the projected line controls the loss
of angle when its direction is removed.
-/

namespace SharpLN.SmoothSA.Flags

open Set Function FiberDescent Degree Ordinary
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false

variable {k n : ℕ} (u : Fin n → E k)

theorem project_bound (w z : E k) (hz : z ∈ previous u) : ‖project u w‖ ≤ ‖w-z‖ := by
  have he := (previous u)ᗮ.norm_starProjection_apply_le (w-z)
  rw [map_sub,Submodule.starProjection_orthogonal_apply_eq_zero hz,sub_zero] at he
  exact he

theorem project_eq (w : E k) : project u w = w - (previous u).starProjection w :=
  Submodule.starProjection_orthogonal_val w

theorem add_projection (v w : E k) (hv : ‖v‖ ≤ 1) {a δ : ℝ} (hd : 0 ≤ δ)
    (h : a ≤ ‖project u w‖) (hs : ∀ t : ℝ, δ ≤ ‖project u v - t • project u w‖) :
    δ*a ≤ ‖project (Fin.snoc u v) w‖ := by
  let U := previous (Fin.snoc u v)
  have he : U = previous u ⊔ Submodule.span ℝ {v} := by
    unfold U previous
    rw [Fin.range_snoc,Submodule.span_insert,sup_comm]
  have hp : U.starProjection w ∈ previous u ⊔ Submodule.span ℝ {v} := he ▸ U.starProjection_apply_mem w
  rw [project_eq]
  refine add_ray (previous u) v w a δ hd hv (fun z hz => h.trans (project_bound u _ z hz)) ?_ hp
  intro t z hz
  have hh := project_bound u (v - t • w) z hz
  rw [map_sub,map_smul] at hh
  exact (hs t).trans hh

end
end SharpLN.SmoothSA.Flags
