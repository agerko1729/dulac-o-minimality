module

public import SharpLN.CoverCriterion
public import SharpLN.BooleanDefinable
public import SharpLN.SharpClosure

@[expose] public section

/-!
# Restriction to definable sets and sharp regrading (§9.3)

The auxiliary compact tests need not be definable. Restrict
Boolean presentation costs to sets definable in the LN and
exponential language before adjoining the sets as new leaves.
The geometric estimate on individual definable cells is a
separate hypothesis and must be independent of family size.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {E U V e u : ℕ → ℕ}

def definableTable (R : Blocks) : Assignment :=
  fun n X F D => Definable X ∧ table compress (sources R) n X F D

/-- Auxiliary compact presentations can be used without adding
any of their nondefinable tests to the target structure. -/
theorem definableTable_local (src : SourceEstimate R E)
    (cov : CoverBounds (sources R) compress U V) (hln : GraphTables R U V)
    (hex : R 2 univ expGraph 2 1) (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    LocalBounds (seeds (definableTable R)) (definableTable R) (coverFormat U) (coverExponent E V) := by
  have h := table_local src cov hln hex he hu hv
  constructor
  · rintro n X F D (ha | hp)
    · cases ha <;> omega
    · exact hp.1
  · rintro n X F D (ha | hp)
    · cases ha <;> omega
    · exact hp.2.1
  · exact fun hx hf hd => ⟨hx.1, h.enlarge hx.2 hf hd⟩
  · rintro n X F D k d (ha | hp) hk hd
    · have hd' : Definable X := ⟨k, d, exp_retain (Cost.atom ha)⟩
      refine ⟨hd', ?_⟩
      cases ha with
      | ln ha => exact h.atom (.ln ha) hk hd
      | exp => exact h.atom .exp (by omega) hd
    · refine ⟨hp.2.2.1, h.enlarge hp.2.2.2 (hk.trans ?_) (hd.trans ?_)⟩
      · unfold coverFormat
        omega
      · have hh := Nat.pow_le_pow_right (by omega : 0 < D+2)
          (show 1 ≤ coverExponent E V F by unfold coverExponent; omega)
        rw [pow_one] at hh
        omega
  · intro n F D p hn hd
    exact ⟨⟨_, _, Cost.poly p⟩, h.poly p hn hd⟩
  · intro n X F D l hn hdep hX
    exact ⟨hdep.definable (fun Y hY => (hX Y hY).1), h.boolean l hn hdep (fun Y hY => (hX Y hY).2)⟩
  · intro n m X Y F D hn hm hc hX
    exact ⟨hc.definable hX.1, h.coord hn hm hc hX.2⟩

/-- Conditional passage from geometry of compact presentations
and separately bounded definable cells to the original costs. -/
theorem effective_of_compact_tables (src : SourceEstimate R E)
    (cov : CoverBounds (sources R) compress U V) (hln : GraphTables R U V)
    (hex : R 2 univ expGraph 2 1)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V)
    (pE : Primrec e) (pU : Primrec u) (hE : Monotone e) (hU : Monotone u)
    (hc : CellBounds (definableTable R) e u) : EffectiveLNExp :=
  of_presentations (definableTable_local src cov hln hex he hu hv) (fun _ _ _ _ h => h.1)
    (coverFormat_primrec pu) (coverExponent_primrec pe pv)
    (coverFormat_mono hu) (coverExponent_mono he hv) pE pU hE hU hc

end

end SharpLN.Presentation
