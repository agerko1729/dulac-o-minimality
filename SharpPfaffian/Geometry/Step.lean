module

public import SharpPfaffian.Geometry.CompactTransfer
public import SharpPfaffian.Smooth.Geometry
public import SharpPfaffian.Smooth.DenseSmooth

@[expose] public section

/-!
# A scalar Pfaffian extension of an arbitrary sharp base

The format schedule is universal. The only calls to the
preceding component estimate can be bounded at one format
fixed independently of that estimate. Partial coefficients
need no regularity. A family of solutions can be named
without adding all the auxiliary regular graph predicates.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

def partitionParameters : Parameters :=
  ⟨Smooth.partitionRate,Smooth.partitionRate,Smooth.partitionRate_primrec,Smooth.partitionRate_primrec,
    Smooth.partitionRate_mono,Smooth.partitionRate_mono⟩

def smoothParameters : Parameters :=
  ⟨Smooth.smoothRate,Smooth.smoothRate,Smooth.smoothRate_primrec,Smooth.smoothRate_primrec,
    Smooth.smoothRate_mono,Smooth.smoothRate_mono⟩

theorem scalar_base {L A : Assignment} {H : ℕ → ℕ} (h : Sharp L A H) :
    ScalarBase A partitionParameters partitionParameters smoothParameters :=
  ⟨Smooth.baseGeometry h,Smooth.basePieces h,Smooth.denseSmooth h⟩

/-- The entire filtration is costed and tabulated. Cell
formats are independent of the preceding rate. -/
theorem scalar_schedule :
    ∃ s : Schedule, ∀ (L A T : Assignment) (H : ℕ → ℕ), Sharp L A H →
      (∀ n X F D, T n X F D → ScalarGraphs A n X F D) →
      Output (adjoin A T) (RelativeBlocks A) s H := by
  obtain ⟨s,hs⟩ := scheduled_scalars partitionParameters partitionParameters smoothParameters
  exact ⟨s,fun L A T H h ht => hs L A T H h (scalar_base h) ht⟩

theorem scalar_step_family :
    ∃ C : Tower.StageRate, ∀ (L A T : Assignment) (H : ℕ → ℕ), Sharp L A H →
      (∀ n X F D, T n X F D → ScalarGraphs A n X F D) →
      ∃ B, Sharp (adjoin A T) B (fun F => C.exponent F (H (C.query F))) := by
  obtain ⟨s,hs⟩ := scalar_schedule
  exact ⟨s.toStage,fun L A T H h hi => ⟨_,(hs L A T H h hi).sharp⟩⟩

theorem scalar_step :
    ∃ C : Tower.StageRate, ∀ L A H, Sharp L A H →
      ∃ B, Sharp (adjoin A (ScalarGraphs A)) B (fun F => C.exponent F (H (C.query F))) := by
  obtain ⟨C,hc⟩ := scalar_step_family
  exact ⟨C,fun L A H h => hc L A _ H h (fun _ _ _ _ hx => hx)⟩

theorem scalar_extension {L A T : Assignment} {H : ℕ → ℕ} (h : Sharp L A H) (ph : Primrec H)
    (ht : ∀ n X F D, T n X F D → ScalarGraphs A n X F D) : Effective (adjoin A T) := by
  obtain ⟨s,hs⟩ := scalar_schedule
  exact ⟨_,s.next H,s.next_primrec ph,(hs L A T H h ht).sharp⟩

end
end SharpLN.Triangular
