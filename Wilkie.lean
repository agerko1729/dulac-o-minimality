module

public import Wilkie.WilkieSection4LiteralZeroInduction
public import Wilkie.WilkieDirectTraceExactResidualPipeline

@[expose] public section

/-!
# Complement theorem for smooth differential families

This file assembles the generalization of Artem Chernikov's Lean proof.
For the mathematical sources, attribution and changes see Wilkie/NOTICE.md.
-/

namespace Wilkie

variable {G : (d : ℕ) → Set (RealEuclideanFunction d)}

/-- The cover can be retained for use in the definability of components. -/
theorem bounded_covers (h : IsSmoothFamily G) (hf : HasUniformFiberFiniteness G) :
    WilkieBoundedProjectedClosedLiftCellCoverProperty
      (charbonnelClosure (literalZeroSetFamily G)) := by
  obtain ⟨hg, hs, _⟩ := h.properties
  have ht := charbonnelBoundedProjectionCoherentEnrichedCellCoverTowerAssembly_of_literalZeroInduction
    hg hs hf
  intro n q hn B hc hB
  exact charbonnelBoundedClosedBoundaryCellCoverAssembly_of_projectionCoherentTowers hg hs ht
    (h.charbonnelClosedBoundaryCarrierProperty_of_category hf) hn hc hB

theorem complement (h : IsSmoothFamily G) (hf : HasUniformFiberFiniteness G)
    {n : ℕ} (hn : 0 < n) {A : Set (RealEuclidean n)}
    (hA : A ∈ charbonnelClosure (literalZeroSetFamily G) n) :
    Aᶜ ∈ charbonnelClosure (literalZeroSetFamily G) n :=
  charbonnelClosure_compl_mem_of_boundedProjectedClosedLiftCellCovers
    (literalZeroSet_charbonnelClosure_positiveArityOMinimalWeakSetStructure
      h.properties.1 h.properties.2.1 hf) (bounded_covers h hf) hn hA

end Wilkie
