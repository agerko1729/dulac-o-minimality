module

public import SharpLN.ChartTables
public import SharpLN.StratumCriterion
public import SharpLN.RankStrata

@[expose] public section

/-!
# Effective sharp o-minimality from counts and rank strata

The graph products needed here use the normalized chain
states and the exponential graph. The smooth stratification
hypothesis concerns these compact sources alone.
-/

namespace SharpLN.Presentation

open LN Annular Filtration CompactInduction

set_option autoImplicit false

variable {E U V : ℕ → ℕ}

theorem effective_of_chart_strata (h : OrdinaryEstimate E)
    (hs : RankStrata ChartBlocks U V) (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (hu : Monotone U) (hv : Monotone V) : EffectiveLNExp := by
  obtain ⟨P,pP,hP,src⟩ := chart_sources_of_ordinary pe h
  have hw := walls_of_projection_strata src hs.projections hP hu hv
  have mp := wallTotal_primrec (major_primrec pP pu pv)
  have mm := wallTotal_mono (major_mono hP hu hv)
  have hc := covers_of_primitive_walls src hw hP mm mm
  have cp := coverTotal_primrec (major_primrec pP mp mp)
  have cm := coverTotal_mono (major_mono hP mm mm)
  obtain ⟨H,hp,hm,cov,hl⟩ := chart_tables (Charts.counts_of_ordinary (h 1)) src hP hc cm cm
    (Charts.countBound_primrec pe) pP cp cp
  have hb := definableTable_local src cov hl ChartBlocks.exp hP hm hm
  exact Arity.effective hb cov (coverFormat_primrec hp) (coverExponent_primrec pP hp) hp hp
    (coverFormat_mono hm) (coverExponent_mono hP hm) hm hm

end SharpLN.Presentation
