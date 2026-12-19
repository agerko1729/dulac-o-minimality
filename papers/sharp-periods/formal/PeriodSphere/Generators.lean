module

public import PeriodSphere.Slice

@[expose] public section

/-!
# Equivalence between smooth affine periods and semialgebraic integrals
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open SharpLN.Filtration Converse

/-- The generator class contains only complex sphere periods.
The cycle, form, branch domain and both output coordinates are fixed
by the input polynomials. -/
inductive Affine : DataClass
  | mk {a n q : ℕ} (P : System a n q) (hn : 0 < n) : Affine P.presentation

variable {a b m N r : ℕ} {Z : Branch b a m N r} {K : ℕ → ℕ} {L : Assignment}

theorem Affine.given (h : Affine Z) : Stokes.Given Z := by
  cases h with | mk P _ => exact P.given

abbrev Generated (K : ℕ → ℕ) := Periods Affine K

def Contains (L : Assignment) :=
  ∀ a n q (P : System a n q), 0 < n → Def L P.graph

theorem generated (K : ℕ → ℕ) (L : Assignment) : Included (Generated K) L ↔ Contains L := by
  constructor
  · intro h a n q P hn
    rw [← P.graph_eq]
    exact h.atom (Periods.graph P.presentation (Affine.mk P hn))
  intro h
  apply periods_included
  intro _ _ _ _ _ _ hz
  cases hz with
  | mk P hn => rw [P.graph_eq]; exact h _ _ _ P hn

theorem Contains.primitive (h : Contains L) : Primitive L :=
  fun _ _ _ hn p H => Regularized.definable p H (h _ _ _ (Regularized.model p H) hn)

theorem contains_of_integrals (h : Integrals L) : Contains L := by
  intro _ _ _ P _
  rw [← P.graph_eq]
  exact h.embedded P.given.embedded

/-- The equivalence is uniform over expansions of the ordered
real field, with real parameters. -/
theorem period_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Generated K) L ↔ Integrals L := by
  rw [generated]
  exact ⟨fun h => h.primitive.integrals,contains_of_integrals⟩

theorem all_integrals (K : ℕ → ℕ) : Integrals (Generated K) :=
  (period_language K _).mp (fun _ _ h => h)

/-- Any class containing these generators and admitting the
embedded semialgebraic integration pairing defines the same sets. -/
theorem between {C : DataClass} (K : ℕ → ℕ) (L : Assignment)
    (lo : ∀ b a m N r (Z : Branch b a m N r), Affine Z → C Z)
    (hi : ∀ b a m N r (Z : Branch b a m N r), C Z → Triangulating.Embedded Z) :
    Included (Periods C K) L ↔ Integrals L := by
  constructor
  · intro h
    apply (period_language K L).mp
    exact periods_included K (fun _ _ _ _ _ Z hz => h.atom (Periods.graph Z (lo _ _ _ _ _ Z hz)))
  intro h
  exact periods_included K (fun _ _ _ _ _ Z hz => h.embedded (hi _ _ _ _ _ Z hz))

theorem differential_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Periods Stokes.Given K) L ↔ Integrals L :=
  between K L (fun _ _ _ _ _ _ h => h.given) (fun _ _ _ _ _ _ h => h.embedded)

theorem embedded_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Periods Triangulating.Embedded K) L ↔ Integrals L :=
  between K L (fun _ _ _ _ _ _ h => h.given.embedded) (fun _ _ _ _ _ _ h => h)

theorem geometric_language (K : ℕ → ℕ) (L : Assignment) :
    Included (Periods Geometric K) L ↔ Integrals L := by
  refine ⟨fun h => (embedded_language K L).mp ?_,fun h => h.include_geometric K⟩
  apply periods_included
  intro _ _ _ d _ Z hz
  obtain ⟨s,hs,hg⟩ := hz.triangulated
  let X := Triangulating.withSlots Z s hs
  let Y := X.resize (A := faceSize (Triangulating.geometry d)) (by have := faceSize_large (Triangulating.geometry d); omega)
  have hY : Geometric Y := by
    intro y hy
    obtain ⟨W,hW,⟨Q⟩⟩ := hg y hy
    exact ⟨W,hW,⟨Q.charts⟩⟩
  exact h.atom (Periods.graph Y hY)
end SharpPeriods.Sphere
