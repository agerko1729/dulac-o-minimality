module

public import SharpLN.SmoothLevelTarget
public import SharpLN.SmoothSubpiece

@[expose] public section

/-!
# Coordinates of the factored map

On the regular equation kernel the projected differential
is injective even after perturbation. Completing the
equations by the target map thus gives a smooth inverse.
-/

namespace SharpLN.SmoothSA

open Set Function Filter FiberDescent
open scoped Topology ContDiff

noncomputable section

set_option autoImplicit false

variable {m q k D d n : ℕ} {b η t : ℝ} {p : Piece m k}
  (c : Presentation q b η D p) (P : Patch m d)

def target := c.L ∘ c.H

theorem target_deriv {x : E m} (hx : x ∈ c.K) :
    fderiv ℝ (target c) x = c.L.comp ((c.A x).comp (c.B x)) :=
  (c.L.hasStrictFDerivAt.comp x (c.derivative x hx)).hasFDerivAt.fderiv

theorem projection_zero (L : E q →L[ℝ] E n) (hl : ∀ w, ‖L w‖ ≤ ‖w‖)
    (ht : η < t) {x : E m} (hx : x ∈ c.K) (v : E q)
    (ha : t * ‖v‖ ≤ ‖L v‖) (hz : L (c.A x v) = 0) : v = 0 := by
  have h := (hl (c.A x v - v)).trans (c.close_A x hx v)
  rw [map_sub,hz,zero_sub,norm_neg] at h
  by_contra hn
  exact (not_le_of_gt (mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hn))) (ha.trans h)

theorem Patch.target_bijective (hs : P.sourceE ⊆ p.source) (hr : P.r+k=m) (ht : η < b)
    {x : E m} (hx : x ∈ P.sourceE) :
    Bijective ((fderiv ℝ (level P.polys) x).prod (fderiv ℝ (target c) x)) := by
  let F := (fderiv ℝ (level P.polys) x).prod (fderiv ℝ (target c) x)
  have hi : Injective F := by
    intro u v he
    let w := u-v
    have hz : F w = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr he)
    have hw : coords w ∈ P.plane (coords x) :=
      (level_deriv P.polys x w).symm.trans (congrArg Prod.fst hz)
    have hL : fderiv ℝ (target c) x w = 0 := congrArg Prod.snd hz
    rw [target_deriv c (c.included (hs hx))] at hL
    have hb := projection_zero c c.L c.projection ht (c.included (hs hx)) (c.B x w)
      (P.inherits_angle c hs _ hx _ hw) hL
    have he' := P.inherits_injection c hs _ hx _ hw hb
    exact sub_eq_zero.mp ((EuclideanSpace.equiv (Fin m) ℝ).map_eq_zero_iff.mp he')
  have hh : Module.finrank ℝ (E m) = Module.finrank ℝ (Space P.r × E k) := by simpa [E,Space] using hr.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hh).mp hi⟩

abbrev Patch.Target (x : p.source) := LevelTarget p.map x (level P.polys) (target c)

theorem Patch.target_chart (hs : p.source = P.sourceE) (hr : P.r+k=m) (ht : η < b) (x : p.source) :
    Nonempty (P.Target c x) := by
  have hx : x.val ∈ P.sourceE := hs ▸ x.prop
  have hf : ContDiffAt ℝ ∞ (level P.polys) x.val := ((level_smooth P.polys).of_le le_top).contDiffAt
  have hg : ContDiffAt ℝ ∞ (target c) x.val := c.L.contDiff.contDiffAt.comp _ (c.smooth _ (c.included x.prop))
  refine level_target _ _ _ _ hf hg ?_ ?_ ?_ (P.target_bijective c hs.ge hr ht hx)
  · exact fun u hu => P.zero _ (show u ∈ P.sourceE from hs ▸ hu)
  · exact fun y => (congrFun c.map_eq y).symm
  · have h := ((EuclideanSpace.equiv (Fin m) ℝ).continuous.tendsto x.val).eventually (P.local_eq _ hx)
    exact h.mono fun _ hy hz => hs.ge (hy hz)

end
end SharpLN.SmoothSA
