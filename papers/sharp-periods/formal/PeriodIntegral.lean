module

public import PeriodBridge.Arithmetic
public import PeriodBridge.Closure
public import PeriodBridge.Theorem
public import PeriodKatz.Theorem

@[expose] public section

/-!
# Uniform graphs of semialgebraic integrals

The argument gives a uniform monotone bound. No coefficients of
the integrand or of its domain occur in that bound. Here the
sizes of the logarithmic charts are selected by finite choice.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open SharpLN.LN SharpPeriods.Boxes Set MvPolynomial Volumes AlgebraicChart Horizontal Flat.Volume

variable {m d l : ℕ} {D : Sys m d l}

theorem source_into (D : Sys m d l) (b : ℕ) :
    MapsTo (baseMap (source D b).map) (source D b).source {x | eval x (Nil.den D) ≠ 0} := by
  change MapsTo (baseMap (coordinates _)) (interior D) _
  rw [coordinates_map]
  exact fun x hx => (base_real D x).mpr hx.1

theorem nil_charts {s : Finset (J m d l)} {L : Values m d l} (c : GKZ.Certificate D s L) :
    ∃ j, Charts D c.laws.flat j := by
  obtain ⟨N⟩ := Nil.of_gkz c.laws
  obtain ⟨b,hb⟩ := Principal.cover_of_nil (den_nonzero D) (principal D c.laws.flat) N
  obtain ⟨A⟩ := hb (b+1) (by omega)
  exact exists_charts (A.family (source D b) (source_into D b))

theorem log_estimate (m d l : ℕ) (hd : 0 < d) : ∃ j, LogEstimate m d l j := by
  obtain ⟨D,s,L,c⟩ := GKZ.weighted_volume m d l hd
  obtain ⟨j,h⟩ := nil_charts c
  exact ⟨j,D,s,L,c.integral.data,h⟩

theorem log_bound : ∃ S, LogBound S := by
  classical
  have h (m d l : ℕ) : ∃ j, 0 < d → LogEstimate m d l j := by
    by_cases hd : 0 < d
    · obtain ⟨j,hj⟩ := log_estimate m d l hd
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun he => (hd he).elim⟩
  choose j hj using h
  let S (n : ℕ) := Finset.univ.sup (fun z : Fin (n+1) × Fin (n+1) × Fin (n+1) => j z.1 z.2.1 z.2.2)
  refine ⟨S,fun n m d l _ hd hn => ⟨j m d l,?_,hj m d l hd⟩⟩
  let z : Fin (n+1) × Fin (n+1) × Fin (n+1) := (⟨m,by omega⟩,⟨d,by omega⟩,⟨l,by omega⟩)
  exact Finset.le_sup (f := fun z : Fin (n+1) × Fin (n+1) × Fin (n+1) => j z.1 z.2.1 z.2.2)
    (Finset.mem_univ z)

def VolumeClaims : Prop :=
  ∀ m d l, 0 < d → ∃ F E, Psi _ (weightedGraph (Set.univ : Set (Arrangement m d l))) F E

theorem volumes_verified : VolumeClaims := by
  intro m d l hd
  obtain ⟨j,D,s,L,hc,hA⟩ := log_estimate m d l hd
  have h : WeightedEstimate m d l (cost j) (cost j) :=
    ⟨genericSet D.den,generic_dense _ D.nonzero,chart_cost hc hA⟩
  exact ⟨_,_,full_cost h⟩

def IntegralClaims : Prop :=
  ∃ W, Monotone W ∧ WeightedBound W ∧ Monotone (integralPrice W) ∧ IntegralBound (integralPrice W)

theorem integrals_verified : IntegralClaims := by
  obtain ⟨S,h⟩ := log_bound
  exact ⟨envelope S,envelope_mono S,h.weighted,integralPrice_mono (envelope_mono S),h.weighted.integral⟩

end SharpPeriods.Bridge
