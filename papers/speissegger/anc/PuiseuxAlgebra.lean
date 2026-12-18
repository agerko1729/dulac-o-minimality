module
public import PuiseuxConvergent

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Puiseux
set_option autoImplicit false

variable {b c : ℝ → ℝ} {v w : ℝ}

theorem Germ.congr (h : Germ b) (he : b =ᶠ[𝓝[>] 0] c) : Germ c := by
  obtain ⟨r,v,B,hv,hb⟩ := h
  exact ⟨r,v,B,hv,he.symm.trans hb⟩

theorem Germ.power (r : ℚ) : Germ (H r) :=
  ⟨r,1,fun _ => 1,Conv.const _,.of_forall fun _ => (mul_one _).symm⟩

theorem Germ.const (v : ℝ) : Germ (fun _ => v) := (Conv.const v).germ

theorem Germ.mul (ha : Germ b) (hb : Germ c) : Germ (fun x => b x*c x) := by
  obtain ⟨r,v,A,hA,ha⟩ := ha
  obtain ⟨s,w,B,hB,hb⟩ := hb
  refine ⟨r+s,_,_,hA.mul hB,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin] with x h k hx
  rw [h,k,H_add hx]; ring

theorem Germ.add (ha : Germ b) (hb : Germ c) : Germ (fun x => b x+c x) := by
  obtain ⟨r,v,A,hA,ha⟩ := ha
  obtain ⟨s,w,B,hB,hb⟩ := hb
  let t := min r s
  have h₁ := hA.scale (sub_nonneg.mpr (show t ≤ r from min_le_left _ _))
  have h₂ := hB.scale (sub_nonneg.mpr (show t ≤ s from min_le_right _ _))
  refine ⟨t,_,_,h₁.add h₂,?_⟩
  filter_upwards [ha,hb,self_mem_nhdsWithin] with x h k hx
  change b x+c x = H t x * (H (r-t) x * A x + H (s-t) x * B x)
  rw [h,k,H_sub hx,H_sub hx]
  field_simp [H_ne hx]

theorem Germ.sub (ha : Germ b) (hb : Germ c) : Germ (fun x => b x-c x) := by
  simpa [sub_eq_add_neg] using ha.add ((Germ.const (-1)).mul hb)

/-- Above any lower bound on the horizontal exponent the coefficient
extends after ramification. Equality of exponents retains its value. -/
theorem adjusted {r t : ℚ} {B : ℝ → ℝ} (h : Conv B v)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), b x = H r x * B x) (hl : t ≤ r) :
    Conv (fun x => b x / H t x) (if t = r then v else 0) := by
  have hs := h.scale (sub_nonneg.mpr hl)
  simp only [sub_eq_zero,eq_comm (a := r)] at hs
  apply hs.congr
  filter_upwards [he,self_mem_nhdsWithin] with x he hx
  rw [he,H_sub hx]
  ring

end Speissegger.Puiseux
