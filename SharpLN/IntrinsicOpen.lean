module

public import SharpLN.IntrinsicCoordinates

@[expose] public section

/-!
# Openness in the intrinsic coordinates

The extension budget controls continuity of the unscaled
radii by restriction and multiplication by constants.
-/

namespace SharpLN.LN.Cell

open Set Function Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {n k c : ℕ} {C : Cell n} {δ : ℝ} (hp : 0 < δ) (hl : δ ≤ 1)

include hp hl

private theorem outer_cont {r : Space n → ℂ}
    (h : FunctionBudget (C.extend δ) c (fun x => r x / δ) k) : ContinuousOn r C.domain := by
  have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh := h.continuousOn.mono (C.domain_subset_extend hp hl)
  exact (hh.mul continuousOn_const).congr (fun x _ => (div_mul_cancel₀ (r x) he).symm)

private theorem inner_cont {r : Space n → ℂ}
    (h : FunctionBudget (C.extend δ) c (fun x => (δ : ℂ)*r x) k) : ContinuousOn r C.domain := by
  have he : (δ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hh := h.continuousOn.mono (C.domain_subset_extend hp hl)
  exact (hh.div_const _).congr (fun x _ => (mul_div_cancel_left₀ (r x) he).symm)

theorem freeze_near_original (hb : (C.extend δ).budget k) {z : Space n} (hz : z ∈ C.domain) :
    ∀ᶠ w in 𝓝 z, C.freeze w ∈ C.domain := by
  induction C generalizing k with
  | nil => exact Eventually.of_forall (fun _ => mem_univ _)
  | @snoc n C F ih =>
    obtain ⟨_,c,u,hc,hf,_⟩ := hb
    have hinit : Continuous (Fin.init : Space (n+1) → Space n) := continuous_pi (fun i => continuous_apply _)
    let p : Space (n+1) → Space n := C.freeze ∘ Fin.init
    let q := fun y : Space (n+1) => y (Fin.last n)
    have htend : Tendsto p (𝓝 z) (𝓝[C.domain] (Fin.init z)) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [p,comp_apply,freeze_eq hz.1] using (C.freeze.continuous.comp hinit).tendsto z,
        (hinit.tendsto z).eventually (ih hc hz.1)⟩
    have hq := (continuous_apply (Fin.last n)).tendsto z
    have hF : ∀ᶠ w in 𝓝 z, F.contains (p w) ((F.mask : ℂ) * q w) := by
      cases F with
      | point => exact Eventually.of_forall (fun _ => by simp [Fiber.contains,Fiber.mask])
      | disc r =>
        have he := hq.norm.eventually (gt_mem_nhds (show ‖q z‖ < ‖r‖ from hz.2))
        simpa only [q,Fiber.contains,Fiber.mask,Complex.ofReal_one,one_mul] using he
      | punctured r =>
        have ht := ((outer_cont hp hl hf _ hz.1).tendsto.comp htend).norm
        filter_upwards [hq.eventually (eventually_ne_nhds hz.2.1),hq.norm.eventually_lt ht hz.2.2] with w hw he
        simp only [Fiber.mask,Complex.ofReal_one,one_mul]
        exact ⟨hw,he⟩
      | annulus r t =>
        obtain ⟨_,_,hr,ht,_⟩ := hf
        have h₁ := ((inner_cont hp hl hr _ hz.1).tendsto.comp htend).norm
        have h₂ := ((outer_cont hp hl ht _ hz.1).tendsto.comp htend).norm
        filter_upwards [h₁.eventually_lt hq.norm hz.2.1,hq.norm.eventually_lt h₂ hz.2.2] with w hw he
        simp only [Fiber.mask,Complex.ofReal_one,one_mul]
        exact ⟨hw,he⟩
    filter_upwards [htend.eventually self_mem_nhdsWithin,hF] with w hw hfw
    simp only [domain,mem_ofPred_eq,freeze_init,freeze_last]
    exact ⟨hw,hfw⟩


theorem intrinsic_open (hb : (C.extend δ).budget k) : IsOpen C.intrinsic := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [(C.pad.continuous.tendsto x).eventually
    (freeze_near_original hp hl hb hx)] with y hy
  change C.pad y ∈ C.domain
  rwa [← pad_erase,erase_pad] at hy

end
end SharpLN.LN.Cell
