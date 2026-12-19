module

public import SharpLN.RealCellIntervals

/-!
# Neighborhoods in the non-point coordinates

Freezing the point coordinates is a complex linear map.
Its inverse image of the cell contains a neighborhood of
each cell point. This applies to variable annular radii.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN.Cell

open Set Function Filter
open scoped Topology

noncomputable section

variable {n k : ℕ} {C : Cell n}

def freeze (C : Cell n) : Space n →L[ℂ] Space n :=
  ContinuousLinearMap.pi (fun i => (C.mask i : ℂ) • (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ))

theorem freeze_apply (C : Cell n) (z : Space n) (i : Fin n) :
    C.freeze z i = (C.mask i : ℂ) * z i := rfl

theorem freeze_init (C : Cell n) (F : Fiber n) (z : Space (n+1)) :
    Fin.init ((C.snoc F).freeze z) = C.freeze (Fin.init z) := by
  ext i
  simp [Fin.init,freeze_apply,mask]

theorem freeze_last (C : Cell n) (F : Fiber n) (z : Space (n+1)) :
    (C.snoc F).freeze z (Fin.last n) = (F.mask : ℂ) * z (Fin.last n) := by
  simp only [freeze_apply,mask,Fin.snoc_last]

theorem freeze_eq {z : Space n} (hz : z ∈ C.domain) : C.freeze z = z := by
  induction C with
  | nil => exact Subsingleton.elim _ _
  | snoc C F ih =>
    refine funext (Fin.lastCases ?_ fun j => ?_)
    · rw [freeze_last]
      cases F with
      | point => simp [Fiber.mask,show z (Fin.last _) = 0 from hz.2]
      | disc | punctured | annulus => simp [Fiber.mask]
    · exact congrFun ((freeze_init _ _ _).trans (ih hz.1)) j

theorem freeze_near (hb : C.budget k) {z : Space n} (hz : z ∈ C.domain) :
    ∀ᶠ w in 𝓝 z, C.freeze w ∈ C.domain := by
  induction C generalizing k with
  | nil => exact Eventually.of_forall (fun _ => mem_univ _)
  | @snoc n C F ih =>
    obtain ⟨_,c,u,hc,hf,_⟩ := hb
    have hinit : Continuous (Fin.init : Space (n+1) → Space n) := continuous_pi (fun i => continuous_apply _)
    let p : Space (n+1) → Space n := C.freeze ∘ Fin.init
    let q := fun y : Space (n+1) => y (Fin.last n)
    have hp : Tendsto p (𝓝 z) (𝓝[C.domain] (Fin.init z)) := tendsto_nhdsWithin_iff.mpr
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
        have ht := ((FunctionBudget.continuousOn hf _ hz.1).tendsto.comp hp).norm
        filter_upwards [hq.eventually (eventually_ne_nhds hz.2.1),hq.norm.eventually_lt ht hz.2.2] with w hw he
        simp only [Fiber.mask,Complex.ofReal_one,one_mul]
        exact ⟨hw,he⟩
      | annulus r t =>
        obtain ⟨_,_,hr,ht,_⟩ := hf
        have h₁ := ((hr.continuousOn _ hz.1).tendsto.comp hp).norm
        have h₂ := ((ht.continuousOn _ hz.1).tendsto.comp hp).norm
        filter_upwards [h₁.eventually_lt hq.norm hz.2.1,hq.norm.eventually_lt h₂ hz.2.2] with w hw he
        simp only [Fiber.mask,Complex.ofReal_one,one_mul]
        exact ⟨hw,he⟩
    filter_upwards [hp.eventually self_mem_nhdsWithin,hF] with w hw hfw
    simp only [domain,mem_ofPred_eq,freeze_init,freeze_last]
    exact ⟨hw,hfw⟩

theorem mask_or_frame (C : Cell n) (z : Space n) (i : Fin n) :
    C.mask i = 1 ∨ C.frame z i = 0 := by
  induction C with
  | nil => exact i.elim0
  | snoc C F ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases F <;> simp [mask,frame,Fiber.mask,Fiber.weight]
    · simpa only [mask,frame,Fin.snoc_castSucc] using ih (Fin.init z) j

theorem freeze_update {z : Space n} (hz : z ∈ C.domain) {i : Fin n} (hi : C.mask i = 1) (t : ℂ) :
    C.freeze (update z i t) = update z i t := by
  ext j
  by_cases he : j = i
  · subst j; simp [freeze_apply,hi]
  · rw [freeze_apply,update_of_ne he,← freeze_apply,freeze_eq hz]

end

end SharpLN.LN.Cell
