module

public import DulacOmin.Counting
public import Hilbert16.Main

@[expose] public section

/-! # The analytic class common to both theorems -/

noncomputable section

open Set Hilbert16 Hilbert16.Interior.Bridge

namespace DulacOmin

/-- The source rings permit atoms from different fields in the same system. -/
def sourceAtoms : Set Atom := {a | a.Channels sourceRings}

theorem source_tests : Tests sourceAtoms :=
  tests_of_channels (fun _ ha => ha) initial_source

theorem source_supply : Supply sourceAtoms := supply_source

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem source_componentBound {D : Datum P X Y} (h : Code sourceAtoms D.dom.U D.basic) :
    D.ComponentBound :=
  componentBound_of_code source_tests h

theorem source_sign_bound {m : ℕ} {g : Fin m → P × X → ℝ} {f : P × X → Y}
    (ha : ∀ i, AnalyticOnNhd ℝ (g i) univ) (hc : ∀ i, Code sourceAtoms univ (g i))
    (ha' : AnalyticOnNhd ℝ f univ) (hc' : Code sourceAtoms univ f) :
    ∃ N : ℕ, ∀ p : P, ENat.card (ConnectedComponents
      {x : X | (∀ i, 0 < g i (p, x)) ∧ f (p, x) = 0}) ≤ N :=
  sign_bound source_tests ha hc ha' hc'

end DulacOmin
