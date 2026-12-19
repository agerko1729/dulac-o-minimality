module

public import SharpLN.CompactCosts
public import SharpLN.VerticalCells
public import SharpLN.BoundaryLimits

@[expose] public section

/-!
# Tests on limiting sections (§8.2)

Coincidence and membership are tested only after taking limits
by projecting an intersection. A connected band meeting no wall
is then compatible with the closed input.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace

set_option autoImplicit false

noncomputable section

variable {n F D : ℕ} {U B : Set (RealSpace n)} {S : Set (RealSpace (n+1))}
variable {f : RealSpace n → ℝ} {W K : Compact (n+1)}

/-- The projected test includes both membership in a compact input
and coincidence of two sections (take a second wall as input). -/
def wallTest (W K : Compact (n+1)) := projectSet (left n 1) (W ⊓ K)

theorem SourceEstimate.wallTest {R : Blocks} {E : ℕ → ℕ} (src : SourceEstimate R E) (hn : n+1 ≤ F)
    (hW : W ∈ family (sources R) (n+1) F D) (hK : K ∈ family (sources R) (n+1) F D) :
    Presentation.wallTest W K ∈ family (sources R) n (F+F) ((D+2)^interExponent E F) :=
  family_projection (src.inter_bound hn hW hK) _

theorem wallTest_eq (hW : (W : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f)
    {x : RealSpace n} (hx : x ∈ U) :
    x ∈ wallTest W K ↔ Fin.snoc x (f x) ∈ K := by
  have hw : Fin.snoc x (f x) ∈ W := by
    have hh : Fin.snoc x (f x) ∈ sectionGraph U f := by simp [sectionGraph, hx]
    rw [← hW] at hh
    exact hh.1
  constructor
  · rintro ⟨y, ⟨hy, hK⟩, he⟩
    change Fin.init y = x at he
    have hh : y ∈ sectionGraph U f := by
      rw [← hW]
      exact ⟨hy, show Fin.init y ∈ U from he.symm ▸ hx⟩
    rw [← he, ← hh.2, Fin.snoc_init_self]
    exact hK
  · exact fun hk => ⟨_, ⟨hw, hk⟩, Fin.init_snoc _ _⟩

theorem wall_compatible (hW : (W : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f)
    (hb : B ⊆ U) (h : B ⊆ wallTest W K ∨ Disjoint B (wallTest W K : Set (RealSpace n))) :
    sectionGraph B f ⊆ K ∨ Disjoint (sectionGraph B f) (K : Set (RealSpace (n+1))) := by
  have he (y : RealSpace (n+1)) (hy : y ∈ sectionGraph B f) :
      Fin.init y ∈ wallTest W K ↔ y ∈ K := by
    rw [wallTest_eq hW (hb hy.1), ← hy.2, Fin.snoc_init_self]
  rcases h with h | h
  · exact .inl (fun y hy => (he y hy).mp (h hy.1))
  · exact .inr (Set.disjoint_left.mpr (fun y hy hk => Set.disjoint_left.mp h hy.1 ((he y hy).mpr hk)))

theorem compatible_away_from_rim {Q : Set (RealSpace (n+1))} (hc : IsPreconnected S)
    (hs : S ⊆ Q) (hr : Disjoint S (rim Q K)) :
    S ⊆ K ∨ Disjoint S (K : Set (RealSpace (n+1))) := by
  by_cases hd : Disjoint S (K : Set (RealSpace (n+1)))
  · exact .inr hd
  left
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨z, hz, hz'⟩ := hits_rim hc hs ⟨y, hy, hy'⟩ ⟨x, hx, hn⟩
  exact Set.disjoint_left.mp hr hz hz'

end

end SharpLN.Presentation
