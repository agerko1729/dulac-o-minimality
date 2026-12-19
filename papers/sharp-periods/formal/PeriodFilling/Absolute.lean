module

public import PeriodCycles.Kernel

@[expose] public section

/-!
# Absolute fillings on finite subcomplexes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

open Transport.Flags

variable {X : Type} [TopologicalSpace X] {n : ℕ} {α : Type} [Fintype α] {A : Set (Vector α)}

def Bounds (c : Chain X n) := ∃ b, boundary X n b = c

theorem Bounds.closed {c : Chain X n} (h : Bounds c) : Closed X n c := by
  obtain ⟨b,rfl⟩ := h
  exact boundary_closed _ _

theorem within_empty {c : Chain X n} (h : c ∈ supports (within ∅ n)) : c = 0 := by
  ext σ
  by_contra hn
  exact h (Finsupp.mem_support_iff.mpr hn) (.single 0)

theorem bounds_iff (c : Chain X n) : Bounds c ↔ residue ∅ n c = 0 := by
  rw [residue_eq_zero_iff]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,by simp⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,(sub_eq_zero.mp (within_empty hb)).symm⟩

theorem finite_fill (hA : A ⊆ std α) (ha : Downward A) {c : Chain A n}
    (h : c ∈ supports (pieces A n)) (hc : Bounds c) :
    ∃ b ∈ supports (pieces A (n+1)), boundary A n b = c := by
  have hz : Downward (∅ : Set (Vector α)) := by intro x hx; exact hx.elim
  obtain ⟨b,hb,hb'⟩ := (finite_kernel hA ha hz h).mp ((bounds_iff _).mp hc)
  exact ⟨b,hb,(sub_eq_zero.mp (within_empty hb')).symm⟩

/-- Keep the filling inside the same ambient subcomplex. -/
theorem ambient_fill (hA : A ⊆ std α) (ha : Downward A) {c : Chain (Vector α) n}
    (h : c ∈ supports (finiteIn A n)) {d : Chain (Vector α) (n+1)}
    (hd : d ∈ supports (within A (n+1))) (hc : boundary _ n d = c) :
    ∃ b ∈ supports (finiteIn A (n+1)), boundary _ n b = c := by
  obtain ⟨u,hu,rfl⟩ := lift_finite h
  rw [← mapping_range] at hd
  obtain ⟨w,rfl⟩ := hd
  rw [boundary_mapping] at hc
  have he := map_injective (incl A) Subtype.val_injective n hc
  obtain ⟨v,hv,hv'⟩ := finite_fill hA ha hu ⟨w,he⟩
  exact ⟨_,map_finite hv,by rw [boundary_mapping,hv']⟩

end SharpPeriods.Filling
