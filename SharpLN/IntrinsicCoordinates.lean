module

public import SharpLN.CellPointMask
public import SharpLN.ChartMember

@[expose] public section

/-!
# Coordinates of the intrinsic germ

Remove the point slots of the cell. Projection and zero
padding are complex linear, and their composite on ambient
space is the point mask.
-/

namespace SharpLN.LN.Cell

open Set Function

noncomputable section

set_option autoImplicit false

variable {n : ℕ} (C : Cell n)

abbrev slots := {i : Fin n // C.mask i = 1}

theorem mask_cases (i : Fin n) : C.mask i = 0 ∨ C.mask i = 1 := by
  induction C with
  | nil => exact i.elim0
  | snoc C F ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases F <;> simp [mask,Fiber.mask]
    · simpa [mask] using ih j

theorem count_slots : (∑ i : Fin n, if C.mask i = 1 then 1 else 0) = C.dim := by
  induction C with
  | nil => simp [dim]
  | snoc C F ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [mask,Fin.snoc_castSucc,Fin.snoc_last,dim,ih]
    cases F <;> simp [Fiber.mask,Fiber.dim]

def index : Fin C.dim ≃ C.slots := by
  classical
  unfold slots
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin,Fintype.card_subtype,Finset.card_filter]
  exact C.count_slots.symm

def erase : Space n →L[ℂ] Space C.dim :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (C.index i).val

def pad : Space C.dim →L[ℂ] Space n :=
  ContinuousLinearMap.pi fun i =>
    if h : C.mask i = 1 then ContinuousLinearMap.proj (C.index.symm ⟨i,h⟩) else 0

theorem erase_apply (z : Space n) (i : Fin C.dim) : C.erase z i = z (C.index i).val := rfl

theorem pad_slot (z : Space C.dim) (i : C.slots) : C.pad z i.val = z (C.index.symm i) := by
  simp [pad,i.prop]

theorem erase_pad (z : Space C.dim) : C.erase (C.pad z) = z := by
  funext i
  rw [erase_apply,pad_slot,Equiv.symm_apply_apply]

theorem pad_erase (z : Space n) : C.pad (C.erase z) = C.freeze z := by
  funext i
  rcases C.mask_cases i with h|h
  · simp [pad,freeze_apply,h]
  · rw [freeze_apply,h,Complex.ofReal_one,one_mul]
    exact (C.pad_slot _ ⟨i,h⟩).trans (by simp [erase_apply])

theorem pad_erase_domain {z : Space n} (h : z ∈ C.domain) : C.pad (C.erase z) = z :=
  (C.pad_erase z).trans (freeze_eq h)

theorem pad_erase_extend {δ : ℝ} {z : Space n} (h : z ∈ (C.extend δ).domain) :
    C.pad (C.erase z) = z := by
  rw [pad_erase,show C.freeze = (C.extend δ).freeze from by simp [freeze,mask_extend]]
  exact freeze_eq h

def intrinsic := C.pad ⁻¹' C.domain

theorem pad_image : C.pad '' C.intrinsic = C.domain :=
  subset_antisymm (image_preimage_subset _ _) fun z hz =>
    ⟨C.erase z,by simp [intrinsic,C.pad_erase_domain hz,hz],C.pad_erase_domain hz⟩

end
end SharpLN.LN.Cell
