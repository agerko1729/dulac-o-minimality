module

public import PeriodConnection.System
public import PeriodConnection.Products
public import PeriodTransport.Volume

@[expose] public section

/-!
# The weighted integral in the coefficient chart

The output row has degree at most the number of non-roof
labels. Its entries need no denominator. The number of state
variables and the degree of the differential system depend
only on the fiber dimension and the label and degree bounds.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m d l : ℕ}

theorem numerator_shape :
    Shape (fun z : Input (Slot m d (l+2)) => Transport.volumePoly (read id z))
      ((l+1)*d) (l+1) := by
  have h := Shape.prod univ (fun i : Fin (l+1) => fun _ =>
    input_shape (id : Slot m d (l+2) → _) i.castSucc)
  simpa only [Transport.volumePoly, card_univ, Fintype.card_fin, mul_one] using h

abbrev Output (m d l : ℕ) := States m d (l+2) → MvPolynomial (Slot m d (l+2)) ℝ

structure Represents (T : Pivot m d (l+2)) (L : Output m d l) : Prop where
  degree : ∀ i, (L i).totalDegree ≤ l+1
  value : ∀ s ∈ T.regular, s ∈ Volumes.admissible m d l →
    Volumes.approximation s = ∑ i, eval (flatten s) (L i) * vector s i

theorem Pivot.represents (T : Pivot m d (l+2)) : ∃ L, Represents T L := by
  have hc (i : States m d (l+2)) := (numerator_shape (m := m) (d := d) (l := l)).coeff i.val
  choose L hd he using hc
  refine ⟨L, hd, fun s hs ha => ?_⟩
  rw [Transport.volume_moment ha]
  simp only [he]
  let μ := Transport.functional T.unit_fields hs (Transport.admissible_boundary ha)
  have hk : (Transport.volumePoly s).totalDegree ≤ cutoff m d (l+2) :=
    (Transport.volumePoly_degree s).trans (Nat.mul_le_mul_right _ (by omega))
  exact linear_expand _ hk μ

/-- A nonzero polynomial defines the chart, with a dense open
regular set and polynomial lifts of every coefficient direction.
All states are actual Lebesgue integrals. -/
def VolumeSystem : Prop :=
  ∀ (m d l : ℕ), 0 < d →
    ∃ (T : Pivot m d (l+2)) (h : MvPolynomial (Slot m d (l+2)) ℝ)
      (A : Table m d (l+2)) (L : Output m d l),
      h ≠ 0 ∧ h.totalDegree ≤ (l+2)*count m d (l+2) ∧
      (∀ s, eval (flatten s) h = T.discriminant s) ∧
      IsOpen T.regular ∧ Dense T.regular ∧ Transport.PolyUnits T.regular ∧
      Fintype.card (States m d (l+2)) ≤ count m d (l+2) ∧ System T A ∧ Represents T L

theorem weighted_system : VolumeSystem := by
  intro m d l hd
  obtain ⟨T⟩ := exists_pivot m d (l+2) hd
  obtain ⟨h, hh, he⟩ := T.discriminant_degree id
  obtain ⟨A, ha⟩ := T.has_system hd (by omega)
  obtain ⟨L, hl⟩ := T.represents
  have hz : h ≠ 0 := by
    intro hf
    apply T.regular_base
    have ht := he (flatten T.base)
    rw [hf, map_zero] at ht
    exact ht.symm
  exact ⟨T, h, A, L, hz, hh.trans (rows_le _ _ _), fun s => he (flatten s),
    T.open_regular, T.dense_regular, T.unit_fields, states_le _ _ _, ha, hl⟩

end SharpPeriods.Connection
