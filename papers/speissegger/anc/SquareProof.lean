module
public import SquareStatement
public import SquareEdges
public import SquareDistance
public import SquarePolynomial
public import SquareHit
public import SquareFlow
public import SquareIsolation

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

/-- Each translated field is in the same coefficient space as the
    unfolding by the gradient. The product-domain assertion fails in
    every neighbourhood of the reference coefficient. -/
theorem verified : Claim := by
  refine ⟨polycycle,approaches,fun h hh => isolation hh (level_periodic hh),
    fun b hb u hu => ⟨reference_hit hb hu,fun a ha => shifted_miss hb ha⟩,
    coeff,transCoeff,coeff_cont,trans_cont,coeff_zero,coeff_eq,trans_eq,?_⟩
  intro b hb U hU δ hδ
  rw [coeff_zero] at hU
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp ((trans_cont.tendsto 0) hU)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hr hb.1)
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min ha hδ)
  have hab := ha'.trans_le (min_le_right _ _)
  have hua := hu'.trans_le (min_le_left _ _)
  refine ⟨transCoeff a,hrU ?_,u,⟨hu,lt_min (hua.trans hab) (hu'.trans_le (min_le_right _ _))⟩,?_⟩
  · simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ha] using ha'.trans_le (min_le_left _ _)
  rw [show (fun z => plane 7 (transCoeff a,z)) = shifted a from funext (trans_eq a)]
  exact shifted_miss hb ⟨hua,hab⟩

#print axioms verified

end Speissegger.Square
