module

public import PeriodWitness.Point

@[expose] public section

/-!
# Local dominance as a bounded alternating formula
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Metric

namespace SourceTerms

variable {n a j k b s : ℕ} {W : RealSpace k → Source n a j} {V : RealSpace k → Neighborhood n a}
  {y : RealSpace k → Space (n+a)} {z : RealSpace k → Space j} {ε δ : RealSpace k → ℝ}
  (h : SourceTerms b s W) (hv : BallTerms b V) (hy : Coordinates b y) (he : RealTerm b 0 ε)
  (hz : Coordinates b z)

include h hv hy he hz

theorem reaches : Says b 10 (fun x => ∃ t ∈ ball (y x) (ε x),
    t ∈ (W x).good (V x) ∧ point (W x).map t = z x) := by
  apply Says.complexes (h.room.fin h.dim)
  intro m r t ht
  have hu := Coordinates.of_name ht h.room.two
  exact ((Says.ball hu (hy.reindex r) (he.reindex r) h.room.eight).up (by decide)).conj
    ((((h.reindex r).good hu (hv.reindex r)).up (by decide)).conj ((h.reindex r).mapsTo hu (hz.reindex r)))

theorem fills (hd : RealTerm b 0 δ) : Says b 11 (fun x => ∀ w ∈ ball (z x) (δ x),
    ∃ t ∈ ball (y x) (ε x), t ∈ (W x).good (V x) ∧ point (W x).map t = w) := by
  apply Says.allComplexes (h.room.fin h.dest)
  intro m r t ht
  have hu := Coordinates.of_name ht h.room.two
  exact ((Says.ball hu (hz.reindex r) (hd.reindex r) h.room.eight).up (by decide)).imp
    ((h.reindex r).reaches (hv.reindex r) (hy.reindex r) (he.reindex r) hu)

omit hz

theorem contains_ball : Says b 13 (fun x => ∃ z : Space j, ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ball z δ,
    ∃ t ∈ ball (y x) (ε x), t ∈ (W x).good (V x) ∧ point (W x).map t = w) := by
  apply Says.complexes (h.room.fin h.dest)
  intro m r z hz
  apply Says.real (le_trans (by decide) h.room.two)
  intro p u δ hd
  have hδ := hd.term (d := 0) h.room.two
  exact ((hδ.pos h.room.two).up (by decide)).conj ((h.reindex (u ∘ r)).fills
    (hv.reindex (u ∘ r)) (hy.reindex (u ∘ r)) (he.reindex (u ∘ r))
      ((Coordinates.of_name hz h.room.two).reindex u) hδ)

omit he hy

theorem dominant : Says b 15 (fun x => (W x).dominant (V x)) := by
  unfold Source.dominant
  apply Says.allComplexes (h.room.fin h.dim)
  intro m r y hy
  have hy' := Coordinates.of_name hy h.room.two
  apply Says.imp (((h.reindex r).good hy' (hv.reindex r)).up (by decide))
  apply Says.allReal (le_trans (by decide) h.room.two)
  intro p u ε he
  have hε := he.term (d := 0) h.room.two
  exact ((hε.pos h.room.two).up (by decide)).imp ((h.reindex (u ∘ r)).contains_ball
    (hv.reindex (u ∘ r)) (hy'.reindex u) hε)

end SourceTerms

end SharpPeriods.Witness
