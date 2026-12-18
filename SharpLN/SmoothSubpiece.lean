module

public import SharpLN.SmoothChartDimension
public import SharpLN.SmoothMatrixExpr
public import SharpLN.SmoothChart

@[expose] public section

/-!
# Projected factored maps on regular subpieces

The tangent map of the original chart identifies every
tangent of a subpiece with an original tangent. The
matrix therefore stays injective on the subpiece.
Any new contraction meeting the required angle gives
a presentation with the original compact support.
-/

namespace SharpLN.SmoothSA.Patch

open Set Function Filter FiberDescent Ordinary
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {m k q n D d : ℕ} {b η t : ℝ} {p : Piece m k}
  (P : Patch m d) (c : Presentation q b η D p) (hs : P.sourceE ⊆ p.source)

include hs in
theorem inherits_tangent {x v : Space m} (hx : x ∈ P.source) (hv : v ∈ P.plane x) :
    (point x,point v) ∈ velocities p.source := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  exact velocity_map e.toContinuousLinearMap (S := P.source) (T := p.source)
    (fun _ hy => hs hy) (P.plane_velocity hx hv)

include hs in
theorem inherits_injection (x : Space m) (hx : x ∈ P.source) (v : Space m) (hv : v ∈ P.plane x)
    (hz : c.B (point x) (point v) = 0) : v = 0 := by
  obtain ⟨C⟩ := c.charts ⟨point x,hs hx⟩
  obtain ⟨u,hu⟩ := C.velocity_image (P.inherits_tangent hs hx hv)
  have h₀ : u = 0 := C.rank (by
    rw [map_zero]
    exact (congrArg (c.B (point x)) hu).trans hz)
  rw [h₀,map_zero] at hu
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.map_eq_zero_iff.mp hu.symm

def inclination (L : E q →L[ℝ] E n) (t : ℝ) : Prop :=
  ∀ x ∈ P.source, ∀ v ∈ P.plane x, t * ‖c.B (point x) (point v)‖ ≤ ‖L (c.B (point x) (point v))‖

include hs in
theorem inherits_angle : P.inclination c c.L b :=
  fun x hx v hv => initial_angle c (point x,point v) (P.inherits_tangent hs hx hv)

variable (L : E q →L[ℝ] E n)

include hs in
theorem projected_bijective (ht : 0 < t) (ha : P.inclination c L t) (hd : P.r+n=m)
    (x : E m) (hx : x ∈ P.sourceE) :
    Bijective ((fderiv ℝ (level P.polys) x).prod (L.comp (c.B x))) := by
  let F := (fderiv ℝ (level P.polys) x).prod (L.comp (c.B x))
  have hi : Injective F := by
    intro u v he
    let w := u - v
    have hz : F w = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr he)
    have hw : coords w ∈ P.plane (coords x) :=
      (level_deriv P.polys x w).symm.trans (congrArg Prod.fst hz)
    have hL : L (c.B x w) = 0 := congrArg Prod.snd hz
    have hb : t * ‖c.B x w‖ ≤ ‖L (c.B x w)‖ := ha _ hx _ hw
    rw [hL,norm_zero] at hb
    have hb' : c.B x w = 0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb ht) (norm_nonneg _))
    have he' := P.inherits_injection c hs _ hx _ hw hb'
    exact sub_eq_zero.mp ((EuclideanSpace.equiv (Fin m) ℝ).map_eq_zero_iff.mp he')
  have hh : Module.finrank ℝ (E m) = Module.finrank ℝ (Space P.r × E n) := by simpa [E,Space] using hd.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F.toLinearMap) hh).mp hi⟩

def piece : Piece m n := ⟨P.sourceE,fun x => L (c.H x.val)⟩

def presentation (ht : 0 < t) (ha : P.inclination c L t) (hd : P.r+n=m)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {B : ℕ} (hc : D ≤ B) (hp : d ≤ B) :
    Presentation q t η B (P.piece c L) where
  K := c.K
  compact := c.compact
  included := hs.trans c.included
  locClosed := P.sourceE_locClosed
  H := c.H
  A := c.A
  B := c.B
  L := L
  projection := hL
  map_eq := rfl
  smooth := c.smooth
  derivative := c.derivative
  continuous_B := c.continuous_B
  close_A := c.close_A
  charts := by
    intro x
    refine projected_chart x (level P.polys) L _ (level_smooth _) (fun _ hy => P.zero _ hy)
      ((EuclideanSpace.equiv (Fin m) ℝ).continuous.tendsto x.val |>.eventually (P.local_eq _ x.prop))
      (P.projected_bijective c hs L ht ha hd _ x.prop) ?_
    exact fun v hv => ha _ x.prop _ ((level_deriv _ _ _).symm.trans hv)
  piece_cost := budget_mono P.sourceE_cost hp
  compact_cost := budget_mono c.compact_cost hc
  rule_cost := budget_mono c.rule_cost hc

end
end SharpLN.SmoothSA.Patch
