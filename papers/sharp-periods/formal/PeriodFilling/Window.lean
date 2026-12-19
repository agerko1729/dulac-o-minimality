module

public import PeriodFilling.Price
public import PeriodCycles.Hull

@[expose] public section

/-!
# Affine coordinates on a single face
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {α : Type} [Fintype α] {n k p : ℕ} {N : Budget} {F : Finset α}

def cut (F : Finset α) (x : Vector α) : Vector ↥F := fun i => x i
def pad (F : Finset α) (u : Vector ↥F) : Vector α := fun i => if h : i ∈ F then u ⟨i,h⟩ else 0

omit [Fintype α] in
@[simp] theorem cut_pad (u : Vector ↥F) : cut F (pad F u) = u := by
  ext; simp [cut,pad]

theorem pad_cut {x : Vector α} (h : x ∈ hull F) : pad F (cut F x) = x := by
  funext i
  by_cases hi : i ∈ F
  · simp [pad,hi,cut]
  have hz : x i = 0 := not_ne_iff.mp (fun he => hi (h.2 ((mem_support i).mpr he)))
  simp [pad,hi,hz]

omit [Fintype α] in
theorem LinearSlot.pad {u : RealSpace k → Vector ↥F} (h : LinearSlot u) :
    LinearSlot (Filling.pad F ∘ u) := by
  intro i
  by_cases hi : i ∈ F
  · simpa [Filling.pad,hi] using h ⟨i,hi⟩
  simpa [Filling.pad,hi] using (Rep.const (n := k) 0 1)

theorem pad_mem (u : Vector ↥F) : pad F u ∈ hull F ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, pad F u i = 1 := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [pad] using h.1.1 i.val,h.1.2⟩
  · rintro ⟨h,he⟩
    refine ⟨⟨?_,he⟩,?_⟩
    · intro i; unfold pad; split
      · exact h _
      · exact le_rfl
    · intro i hi; by_contra! hh; simp [pad,hh] at hi

theorem pad_low {u : RealSpace k → Vector ↥F} (h : LinearSlot u) (hc : Short N F.card) :
    Low N (p+2) (fun z => pad F (u z) ∈ hull F) := by
  have h₁ := Low.all (by simpa using hc.fits p) (fun i => Low.le (Rep.const 0 1) (h i) (one_le_height N p))
  have h₂ := Low.eq (Rep.sum h.pad) (Rep.const 1 1) (one_le_height N p)
  exact (h₁.both h₂).iff (fun _ => (pad_mem _).symm)

theorem cut_affine (u : Fin (n+1) → Vector α) : cut F ∘ affine u = affine (cut F ∘ u) := by
  ext x j
  simp [cut,affine_apply]

theorem cut_line (F : Finset α) (t : unitInterval) (x y : Vector α) :
    cut F (line t x y) = (1-t.val) • cut F x + t.val • cut F y := rfl

theorem hull_closed (F : Finset α) : IsClosed (hull F) := by
  have he : hull F = std α ∩ ⋂ i ∉ F, {x | x i = 0} := by
    ext x
    simp only [hull,mem_ofPred_eq,mem_inter_iff,mem_iInter,Finset.subset_iff,mem_support]
    grind
  rw [he]
  exact (compact_std _).isClosed.inter (isClosed_iInter (fun i => isClosed_iInter (fun _ =>
    isClosed_eq (continuous_apply i) continuous_const)))
end SharpPeriods.Filling
