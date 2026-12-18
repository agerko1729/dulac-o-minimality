import Short.RegionStatement
import Short.TilingSeed
import Short.TilingTheorem

/-! Uniqueness on the two-sided initial region follows from uniqueness
of the global real coordinate and the holomorphic identity theorem. -/
noncomputable section
namespace Short.Kneser
open Set

theorem region_unique {L M : ℂ} {F G : ℂ → ℂ} (hf : RegionData L F) (hg : RegionData M G) :
    L = M ∧ EqOn F G (initialRegion L) := by
  obtain ⟨hl,hl₀,hlπ,hf,hi,hn,hr,he⟩ := hf
  obtain ⟨hm,hm₀,hmπ,hg,hi',hn',hr',he'⟩ := hg
  let pt : IsUpperFixed L := ⟨hl,hl₀,hlπ⟩
  have heq : L = M := pt.unique ⟨hm,hm₀,hmπ⟩
  subst M
  refine ⟨rfl,?_⟩
  obtain ⟨A,hA,hFA⟩ := initialData_of_initialRegion pt hf hi hn hr
    (fun z hz hw => he z hw (hz.2.trans_eq pt.radius.symm))
  obtain ⟨B,hB,hGB⟩ := initialData_of_initialRegion pt hg hi' hn' hr'
    (fun z hz hw => he' z hw (hz.2.trans_eq pt.radius.symm))
  have hab : A = B := ((spec_iff A).mp hA.spec).unique ((spec_iff B).mp hB.spec)
  subst B
  have hc : (L.re : ℂ) ∈ closure ({z | F z = G z} \ {(L.re : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hh : L.re < min (L.re+ε) (Real.exp L.re) :=
      lt_min (lt_add_of_pos_right _ hε) (by linarith [Real.add_one_le_exp L.re])
    obtain ⟨t,ht,ht'⟩ := exists_between hh
    have hseg : t ∈ Icc L.re (Real.exp L.re) := ⟨ht.le,ht'.le.trans (min_le_right _ _)⟩
    refine ⟨(t : ℂ),⟨(hFA t hseg).trans (hGB t hseg).symm,?_⟩,?_⟩
    · exact fun h => ht.ne' (Complex.ofReal_injective (mem_singleton_iff.mp h))
    · rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
      have hsmall : t < L.re + ε := ht'.trans_le (min_le_left _ _)
      constructor <;> linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg pt.convex.isPreconnected
    (pt.tile_subset pt.mem_real_left) hc

end Short.Kneser
