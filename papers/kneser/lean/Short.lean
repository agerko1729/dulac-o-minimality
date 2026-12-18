import Short.Existence
import Short.RegionProof
import Short.TailReduction
import Short.KneserConstruction
import Short.RegionUnique
import Short.UnconditionalProof

/-!
# Transexponential o-minimality for ordinary exp

The real and complex preservation theorems are in Short.Results.
The integral construction of Kneser's map is in Short.KneserConstruction.
The unconditional theorem types and the named function T are in
Short.UnconditionalStatement. An independent real construction is
also available in Short.Existence.
-/
namespace Short

theorem base_oMinimal : GraphOMinimal (fun _ _ => False) := by
  obtain ⟨T,_,_,_,_,_,h⟩ := transexponential
  exact reduct h

theorem kneser_graph : Kneser.GraphTheorem :=
  Kneser.graph_reduction analytic_abel_oMinimal base_oMinimal

theorem kneser_classical : Kneser.ClassicalTheorem :=
  Kneser.classical_reduction kneser_oMinimal

theorem kneser_region : Kneser.RegionTheorem :=
  Kneser.region_reduction kneser_classical

theorem tail_oMinimal : TailTheorem :=
  Tail.reduction analytic_abel_oMinimal

namespace Kneser

theorem map_unique : MapUnique := fun _ _ _ _ h h' => region_unique h h'

/-- Joint theorem. In particular the specified inverse graph has a unique
value at every real argument above -2. -/
theorem realization : Realization :=
  realization_of_region map_exists kneser_region kneser_graph

/-- The full real field with all restricted analytic functions, exp and
the named real base-e Kneser tetration is o-minimal. -/
theorem tetration_oMinimal : Preservation :=
  preservation_of_realization realization

theorem graph_oMinimal : GraphPreservation := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_,_⟩ := realization
  exact h

theorem has_coordinate : HasCoordinate := hasCoordinate_of_realization realization

theorem T_eq_expω : T = expω has_coordinate :=
  realization_eq_expω realization has_coordinate

end Kneser

end Short
