module

public import SharpPfaffian.Geometry.UniformStage
public import SharpPfaffian.Uniform.Criterion
public import SharpPfaffian.Tower.Bounds

@[expose] public section

/-!
# The compact presentation implication with universal format bounds

The quantitative cell and table estimates use the preceding
rate only through the rate of the wall and source data at
a fixed format.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

theorem cellTransfer : CellTransfer := by
  intro U V pu mu hv
  have hp := Uniform.stageFormat_primrec pu
  have hm := Uniform.stageFormat_mono mu
  refine ⟨Uniform.stageFormat U,fun h => Uniform.stageExponent U (V h),hp,hm,?_,?_⟩
  · exact Controlled.binary Uniform.stageRate_primrec (fun _ _ _ _ hf hh => Uniform.stageRate_mono hf hh)
      (.fixed hp hm) (hv.shift hp hm)
  · intro L R H hH a
    exact ⟨Uniform.cells_of_walls a.source a.walls a.charges mu (hv.mono hH),
      fun _ _ _ _ hx => Uniform.table_of_walls a.source a.walls a.charges mu (hv.mono hH) hx⟩

def Schedule.toStage (s : Schedule) : Tower.StageRate where
  query := s.format
  exponent := fun F D => s.exponent (s.format F) D
  query_pr := s.pf
  exp_pr := s.pe.comp₂ (s.pf.comp₂ .left) .right
  query_mono := s.mf
  exp_mono := fun hx hy => s.me (s.mf hx) hy
  query_large := s.enlarge
  exp_large := fun F D => s.up (s.format F) D

theorem scheduled_scalars (b c d : Parameters) : ∃ s, ScalarSchedule s b c d :=
  cellTransfer.scalars b c d

end
end SharpLN.Triangular
