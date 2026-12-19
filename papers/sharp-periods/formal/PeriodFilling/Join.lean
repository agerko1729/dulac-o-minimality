module

public import PeriodFilling.Requests
public import PeriodFilling.Residual

@[expose] public section

/-!
# A bounded filling from two triangulations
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

variable {N : Budget} {p q n : ℕ} {X : Type} [TopologicalSpace X] {β : Type} [Fintype β]
  {u : X → Vector β} (A : Atlas N p u) {c : Chain A.K n}

/-- Simultaneous subdivision carries the original boundary to
one that can be straightened face by face. -/
theorem fill_requests (hc : Bounds c) (hp : p+3 ≤ q) (h : Cost N q (u ∘ A.map) c)
    (hn : Short N (n+2)) (hv : Short N (Fintype.card β))
    (B : Atlas N q (coordinates n)) (hb : ∀ i, B.Respects (A.request c i)) :
    ∃ b : Chain A.K (n+1), boundary A.K n b = c ∧ Cost N (q+49*n+62) (u ∘ A.map) b := by
  let H := hb none
  have h₀ := B.adapted H (fun i => hb (some (.inl i)))
  let v := system n (B.shape H)
  have hu := hn.down (Nat.le_succ (n+1))
  have hr : Regular N (q+3) v n := B.regular h₀ (B.shape_range H) (B.anchored H) hu
  let d := action (combined v n) c
  let e := action (passage v n) c
  have he : boundary A.K n e = c - d := passage_cycle (system_compatible h₀) hc.closed
  have hd : Bounds d := by
    obtain ⟨y,hy⟩ := hc
    exact ⟨y-e,by rw [map_sub,hy,he,sub_sub_cancel]⟩
  let j := q+24*n+27
  have hw := h.widen (show q ≤ j by omega)
  have h₁ : Cost N (j+6) (u ∘ A.map) d := hw.acted ((hr.combined hu).widen (by omega)) hu hu hv
  have h₂ : Cost N (j+6) (u ∘ A.map) e := hw.acted ((hr.passage hn).widen (by omega)) hu hn hv
  obtain ⟨z,hz,hz'⟩ := A.fill_faces (A.carried B hb) hd (by omega) h₁ hn hv
  refine ⟨e+z,?_,((h₂.widen (by omega)).add hz').widen (by omega)⟩
  rw [map_add,he,hz]
  exact sub_add_cancel _ _

end Atlas
end SharpPeriods.Filling
