module

public import SharpLN.CoverInduction
public import SharpLN.CoverTransfer
public import SharpLN.MarginDecomposition

@[expose] public section

/-!
# Effective sharp o-minimality from primitive boundary walls (§§7–9)

Both the compact-limit cover and the sharp definable
decomposition now follow by induction. The geometric
estimates on source components and on primitive walls
remain hypotheses.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

variable {E U V : ℕ → ℕ} {R : Blocks}

namespace CompactInduction

open Arity

def coverTotal (H : ℕ → ℕ) (f : ℕ) := grow H (total H (f+1))

theorem coverTotal_primrec {H : ℕ → ℕ} (h : Primrec H) : Primrec (coverTotal H) :=
  (grow_primrec h).comp ((total_primrec h).comp Primrec.succ)

theorem coverTotal_mono {H : ℕ → ℕ} (h : Monotone H) : Monotone (coverTotal H) :=
  fun _ _ hh => grow_mono h (total_mono h (Nat.succ_le_succ hh))

theorem Estimates.covers {H : ℕ → ℕ} (h : Estimates R H E U V) :
    CoverBounds (sources R) compress (coverTotal H) (coverTotal H) := by
  intro n F D hn X hc hx
  have hb : 2 ≤ D+2 := by omega
  have hp : D ≤ (D+2)^(F+2) := by
    have := power_le hb (show 1 ≤ F+2 by omega)
    rw [pow_one] at this
    omega
  obtain ⟨P⟩ := h.ready hb (F+1) (n+1) (by omega) (F+2) (by omega) X
    (hc.trans hp) (fun K hK => ⟨by omega,family_mono (by omega) hp (hx K hK)⟩)
  exact P.table H hb

end CompactInduction

open CompactInduction

/-- Cover all Boolean table leaves without assuming
definability of primitive sets or their limits. -/
theorem covers_of_primitive_walls (src : SourceEstimate R E) (walls : PrimitiveWalls R U V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    CoverBounds (sources R) compress (coverTotal (major E U V)) (coverTotal (major E U V)) := by
  have h : Estimates R (major E U V) E U V := ⟨common_majorant he hu hv,src,walls,
    fun _ => by unfold major; omega,fun _ => by unfold major; omega⟩
  exact h.covers

/-- The geometric hypotheses concern independent graph
blocks on polynomial supports and the boundaries of
primitive projections, before passing to compact limits. -/
theorem effective_of_primitive_walls (src : SourceEstimate MarginBlocks E)
    (walls : PrimitiveWalls MarginBlocks U V) (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) : EffectiveLNExp := by
  have hp := coverTotal_primrec (major_primrec pe pu pv)
  have hm := coverTotal_mono (major_mono he hu hv)
  exact effective_of_margin_covers src (covers_of_primitive_walls src walls he hu hv)
    pe hp hp he hm hm

end SharpLN.Presentation
