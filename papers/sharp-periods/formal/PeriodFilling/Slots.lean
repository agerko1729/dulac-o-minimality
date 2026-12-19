module

public import PeriodFilling.Build
public import PeriodFilling.Uniform

@[expose] public section

/-!
# Filling a finite list with a dimension-dependent exponent
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

open Triangulating (Frame)

variable {X : Type} [TopologicalSpace X] {m n p q : ℕ} {N : Budget} {F : Frame X m}

def TestsFor (F : Frame X m) (D : ℕ) (S : Finset (Simp X n)) :=
  ∀ σ ∈ S, Signs (mapGraph (simplex n) (sample (F.map.comp σ))) D

theorem TestsFor.mono {D E : ℕ} {S : Finset (Simp X n)} (h : TestsFor F D S) (he : D ≤ E) :
    TestsFor F E S := fun σ hσ => (h σ hσ).mono he

theorem list_cost {S : Finset (Simp X n)} (h : TestsFor F (height N p) S)
    (hs : Fits N p S.card) (hn : Short N (n+1)) {c : Chain X n} (hc : c.support ⊆ S) :
    Cost N (p+3) F.map c :=
  ⟨(hs.down (Finset.card_le_card hc)).widen (by omega),
    fun σ hσ => graph_price (σ := F.map.comp σ) (h σ (hc hσ)) (hn.fits p)⟩

def slots (p m n : ℕ) := p+64*m+133*n+192

/-- Compatible with budgets used by earlier geometric operations.
The new exponent occurs only in the output list, independently of
the coefficients of every chain in the input list. -/
theorem fillers_slots (h : Low N p (· ∈ range F.map)) (hm : m ≤ N.dimension) (hn : n+1 ≤ N.dimension)
    (S : Finset (Simp X n)) (hs : Fits N p S.card) (ht : TestsFor F (height N p) S) (hq : slots p m n ≤ q) :
    ∃ T : Finset (Simp X (n+1)), Fits N q T.card ∧ TestsFor F (height N q) T ∧ Fillers S T := by
  let j := p+3+64*m+133*n+188
  have hh : j+1 ≤ q := by unfold slots at hq; omega
  have he (c : Chain X n) (hc : c.support ⊆ S) (hb : Bounds c) :
      ∃ b, boundary X n b = c ∧ Cost N j F.map b :=
    fill (h.widen (show p ≤ p+3 by omega)) hm hn hb (list_cost ht hs (by unfold Short; omega) hc)
  obtain ⟨T,hT,hv,hw⟩ := finite_list S (hs.widen (show p ≤ j by omega)) he
  exact ⟨T,hT.widen hh,fun σ hσ => price_graph (σ := F.map.comp σ) ((hv σ hσ).widen (by omega)),hw⟩

theorem slots_bound (hm : m ≤ N.dimension) (hn : n+1 ≤ N.dimension) :
    slots p m n ≤ p+200*(N.dimension+1) := by unfold slots; omega
end SharpPeriods.Filling
