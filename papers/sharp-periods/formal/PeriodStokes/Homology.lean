module

public import PeriodStokes.Select
public import PeriodStokes.Trace

@[expose] public section

/-!
# Relative tame homology agrees with singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open CategoryTheory Chains Transport Transport.Flags Triangulating

variable {a m n N : ℕ} {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X}
  {F : Frame X m} {t : RealSpace a}

abbrev relativePart (B : Bundle (RealSpace a) X) (t : RealSpace a) : Set (B.space t) :=
  {x | x.val ∈ B.boundary t}

/-- A tame chain bounding in ordinary relative singular homology
already bounds in the subcomplex of tame singular chains. -/
theorem tame_kernel (hs : Signs (F.incidence B.locus) N) (hz : Signs (F.incidence B.boundary) N)
    (hc : IsClosed (relativePart B t)) {c : Chain (B.space t) n}
    (h : c ∈ supports (tame (F.fiber B t) n)) :
    residue (relativePart B t) n c = 0 ↔ ∃ b ∈ supports (tame (F.fiber B t) (n+1)),
      c - boundary (B.space t) n b ∈ supports (within (relativePart B t) n) := by
  constructor
  · intro hr
    let : T2Space X := F.embedding.t2Space
    obtain ⟨D,hD⟩ := trace_budget (S := c.support) h
    let k := a+m+N+D
    obtain ⟨T,_,R,hR,hT⟩ := Core.select (N := k) (by omega)
      (hs.mono (by omega)) (hz.mono (by omega)) hc (trace_compact c.support) (hD.mono (by omega))
    have he : R.ambient t = F.fiber B t := by rw [Triangulation.Realization.ambient,hR]; rfl
    obtain ⟨b,hb,hb'⟩ := Core.chart_filling T t (mem_singleton t) R (by rw [hR]; exact F.embedding.injective)
      (he.symm ▸ h) (within_mono hT _ (trace_supported _ (Finset.Subset.refl _))) hr
    rw [pieces_tame,he] at hb
    exact ⟨b,hb,hb'⟩
  · rintro ⟨b,_,hb⟩
    exact (residue_eq_zero_iff c).mpr ⟨b,hb⟩

theorem tame_represents (hs : Signs (F.incidence B.locus) N) (hz : Signs (F.incidence B.boundary) N)
    (hc : IsClosed (relativePart B t)) (v : H (relativePart B t) n) :
    ∃ c ∈ supports (tame (F.fiber B t) n), Represents (relativePart B t) n c v := by
  let k := a+m+N
  have he : Signs (F.fiber B t '' ∅) k := by
    rw [image_empty]
    exact ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  obtain ⟨T,_,R,hR,_⟩ := Core.select (N := k) (by omega) (hs.mono (by omega))
    (hz.mono (by omega)) hc isCompact_empty he
  let ht := mem_singleton t
  have := T.fiber_iso t ht n
  obtain ⟨u,hu⟩ := ((ModuleCat.epi_iff_surjective ((singular n).map (T.inFiber t ht))).mp inferInstance) v
  obtain ⟨b,hb,hbu⟩ := simplicial_representative T.K T.Z (fun _ h => h.1)
    (core_downward T.domain) (core_downward T.boundary) u
  refine ⟨mapping (underlying (T.inFiber t ht)) n b,?_,hu ▸ hbu.map (T.inFiber t ht)⟩
  have hh := R.tame_mapping t ht hb
  rw [Triangulation.Realization.ambient,hR] at hh
  exact hh

end SharpPeriods.Stokes
