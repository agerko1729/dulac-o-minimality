module

public import SharpLN.VerticalBounds
public import SharpLN.DefinableTables
import all SharpLN.SharpClosure

@[expose] public section

/-!
# Sharp decomposition from separate vertical bounds (§9.3)

The geometric input here only requires pieces individually given
by sections or bands. Their bases may overlap. Cylindrical
alignment and its contribution to the exponent are proved via
the induction in `VerticalBounds`.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {P : Assignment} {R : Blocks} {E U V e u v : ℕ → ℕ}

theorem sharp_vertical (h : LocalBounds (seeds P) P u v) (hc : VerticalBounds P E U) :
    VerticalBounds (Cost (seeds P)) (exponent u v E) (cellFormat u v U) := by
  intro n N F D X hN hx
  let K := (finalBudget u v F).1
  let j := (finalBudget u v F).2
  have hn := arity_le h.arity (hx ⟨0, hN⟩)
  obtain ⟨m, hm, C, hw⟩ := hc n N K ((D+2)^j) X hN (fun i => cost_presentation h (hx i))
  refine ⟨m, hm.trans (scale N D j (E K)), C, ?_⟩
  intro i
  have hd : ((D+2)^j+2)^E K ≤ (D+2)^exponent u v E F := by
    simpa only [zero_add, exponent] using scale 0 D j (E K)
  have hpart := h.enlarge (hw i) (Nat.le_add_left (U K) F) hd
  exact Cost.atom (Or.inr ⟨hn.trans (Nat.le_add_right _ _), by positivity, hpart⟩)

/-- The conclusion includes separate effective estimates for counts
and for individual definable cells. -/
theorem of_vertical (h : LocalBounds (seeds P) P u v)
    (hp : ∀ n X F D, P n X F D → Definable X)
    (hu : Primrec u) (hv : Primrec v) (hmu : Monotone u) (hmv : Monotone v)
    (hE : Primrec E) (hU : Primrec U) (hmE : Monotone E) (hmU : Monotone U)
    (hc : VerticalBounds P E U) : EffectiveLNExp := by
  have hpr : Primrec (cellFormat u v U) :=
    Primrec.nat_add.comp .id (hU.comp (Primrec.fst.comp (finalBudget_primrec hu hv)))
  have hm : Monotone (cellFormat u v U) := fun _ _ hh =>
    Nat.add_le_add hh (hmU (finalBudget_mono hmu hmv hh).1)
  have hr := rules h hp
  have hb := (sharp_vertical h hc).cellBounds hr.definable h.arity
  have pp := VerticalBounds.finalLayers_primrec hpr (exponent_primrec hu hv hE)
  have pm := VerticalBounds.finalLayers_mono hm (exponent_mono hmu hmv hmE)
  exact regrade_of_decomposition hr (Primrec.snd.comp pp) (fun _ _ hx => (pm hx).2)
    (Primrec.fst.comp pp) (fun _ _ hx => (pm hx).1) hb

/-- Geometric inputs sufficient for the full filtration assertion.
The last input does not require aligned bases or connectedness
of the initial vertical pieces. -/
theorem effective_of_vertical_tables (src : SourceEstimate R E)
    (cov : CoverBounds (sources R) compress U V) (hln : GraphTables R U V)
    (hex : R 2 univ expGraph 2 1)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V)
    (pE : Primrec e) (pU : Primrec u) (hE : Monotone e) (hU : Monotone u)
    (hc : VerticalBounds (definableTable R) e u) : EffectiveLNExp :=
  of_vertical (definableTable_local src cov hln hex he hu hv) (fun _ _ _ _ h => h.1)
    (coverFormat_primrec pu) (coverExponent_primrec pe pv)
    (coverFormat_mono hu) (coverExponent_mono he hv) pE pU hE hU hc

end

end SharpLN.Presentation
