module
public import PuiseuxFrame
public import PuiseuxField
public import Speissegger.Terminal.Simple

@[expose] public section
noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Puiseux.Test
open Hilbert16.Projection
set_option autoImplicit false

variable {S : Scalar.System} {U : Generic S.Index} (C : Clock U)
variable {b : ℝ → ℝ}

theorem track_velocities (hc : Tendsto C.τ U.base (𝓝[>] 0)) (hb : Germ b) (r : ℚ)
    (hr : Speissegger.Terminal.Regular S U) (hw : Track U (fun z => (field S z).2)) :
    Track U (drift (side C) ordinate (q C) b r) ∧ Track U (tilted (side C) ordinate (q C) b r) := by
  let f := frame C hc hb r
  have ho := C.expr_offset.trace.track
  have hq : Track U (q C) := (ho.mul hw).div hr.horizontal
  have he : Track U (fun z => euler b (side C z)) :=
    (factored C hc hb.euler).trace.track
  have h := diff hq he
  have hy : Track U (fun z => ordinate z - b (side C z)) := by
    apply (frame C hc hb 0).track.congr
    exact .of_forall fun z => by simp [Speissegger.Terminal.State.z,frame,ordinate,side]
  exact ⟨diff (h.div (powers C r)) ((Track.const U (r:ℝ)).mul f.track),
    diff (h.div hy) (Track.const U (r:ℝ))⟩

theorem regular_chart (hc : Tendsto C.τ U.base (𝓝[>] 0))
    (hr : Speissegger.Terminal.Regular S U) (hw : Track U (fun z => (field S z).2))
    (h : Regular U.filter (side C) ordinate (q C)) : Scalar.covered S U := by
  obtain ⟨b,r,v,hb,ht,hh⟩ := h
  let D := frame C hc hb r
  let V := drift (side C) ordinate (q C) b r
  have hd : Tendsto D.z U.tested (𝓝 v) := D.track.lift ht
  have hv := (track_velocities C hc hb r hr hw).1
  have hm := motions C hc hb r hr
  rcases hh with hzero|⟨ν,f,⟨a,ha,F,hF,hf,he⟩,hu⟩
  · apply hr.stationary D
    filter_upwards [equal hv (Track.const U 0) hzero,hm] with z hz h
    exact h.1.trans (by rw [hz,zero_mul])
  have hφ := pair (powers C a) D.track ((H_lim ha).comp (lift_side C hc)) hd hF
  have hV := equal (hv.div (powers C ν)) hφ he
  have hβ := bounded C hc (Conv.power ha)
  have hG := (Prepare.Factor.expr (power C ν)).div (Prepare.Factor.expr C.expr_offset)
  apply hr.simple D hβ hG hF hd
  · filter_upwards [hV,hm,C.log_deriv,U.from_base.eventually C.positive] with z hg hz hh hx
    have hd' : V z = F (H a (side C z),D.z z) * H ν (side C z) :=
      (div_eq_iff (H_ne hx ν)).mp hg
    calc
      _ = V z * speed C.log z (field S z) := hz.1
      _ = _ := by
        rw [hd',hh.2]
        change F _ * H ν _ * ((field S z).1/C.offset (project z)) =
          (H ν (side C z)/C.offset (project z)) * F (H a (side C z),D.z z) * (field S z).1
        ring
  · change F (0,v) ≠ 0 ∨ deriv (fun t => F (0,t)) v ≠ 0
    rwa [hf v,funext hf]

end Speissegger.Puiseux.Test
