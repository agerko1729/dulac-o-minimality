module

public import PeriodFilling.Anchor
public import PeriodFilling.Replacement
public import PeriodFilling.Passage
public import PeriodFilling.Geometric

@[expose] public section

/-!
# Size of a compatible family of subdivisions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

namespace Atlas

variable {N : Budget} {p n : ℕ} {X : Type} [TopologicalSpace X] {β : Type}
  {u : X → Vector β} (A : Atlas N p u) {σ : Simp (Vector A.α) n}

theorem replace_price (h : Adapted σ) (hr : range σ ⊆ A.K) (ha : Anchor N p σ) (hn : Short N (n+1)) :
    Cost N (p+3) (coordinates n) (replace n σ) := by
  have ht := (replace_spec h).2
  have hh := A.finite_count hn (supports_inter ht (mapping_within σ (fun x => hr (mem_range_self x)) _))
  have he : (mapping σ n (replace n σ)).support.card = (replace n σ).support.card :=
    faithful_count (fun _ _ hh => ContinuousMap.ext (fun x => h.injective (DFunLike.congr_fun hh x))) _
  rw [he] at hh
  refine ⟨hh.widen (Nat.le_succ _),fun τ hτ => ?_⟩
  exact ha.price (reflect_mapping h.injective ht hτ) hn

theorem regular (h : Adapted σ) (hr : range σ ⊆ A.K) (ha : Anchor N p σ) (hn : Short N (n+1)) :
    Regular N (p+3) (system n σ) n := by
  induction n with
  | zero =>
    intro j hj
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    rw [system_top]
    exact A.replace_price h hr ha hn
  | succ n ih =>
    intro j hj
    rcases lt_or_eq_of_le hj with hj | rfl
    · rw [system_lower σ (Nat.le_of_lt_succ hj)]
      have hs : range (face σ 0) ⊆ A.K := fun _ ⟨x,hx⟩ => hr ⟨_,hx⟩
      exact ih (h.face 0) hs ha.face (hn.down (Nat.le_succ _)) j (Nat.le_of_lt_succ hj)
    · rw [system_top]
      exact A.replace_price h hr ha hn

end Atlas
end SharpPeriods.Filling
