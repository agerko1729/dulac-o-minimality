module

public import SharpPfaffian.Geometry.Ranks

@[expose] public section

/-!
# The projection alternatives without polynomial level tests

Adapt `SharpLN.RankStrata` to a patch before adding any
auxiliary coordinates. The base projection is either small in
Hausdorff dimension or relatively open on the whole carrier.
-/

namespace SharpLN.Triangular.Patch

open LN Presentation Set Module Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m n j : ℕ} {W : Set (RealSpace m)} {P : Model W} (T : Patch P)
    (hj : j ≤ m)

include hj in
theorem regular (e : Fin (n+1) ↪ Fin m) (hd : n < T.dimension j) {x : RealSpace m} (hx : x ∈ (T.carrier j)) :
    RegularLift (T.carrier j) e x := by
  obtain ⟨k,⟨c⟩⟩ := T.sheets hj hx
  let p := linearProject e
  by_cases h : (P.plane T.plane j x).map p.toLinearMap = ⊤
  · obtain ⟨C,_,hC,hs,ht,hi⟩ := c.opens p h univ_mem
    exact ⟨C,hs.trans inter_subset_left,hC,ht.isPreconnected,.inl (mem_interior_iff_mem_nhds.mpr hi)⟩
  · have hl : finrank ℝ ((P.plane T.plane j x).map p.toLinearMap) < n+1 := by
      simpa using Submodule.finrank_lt h
    have hn : ∃ v ∈ P.plane T.plane j x, p v = 0 ∧ v ≠ 0 := by
      by_contra! hzero
      have he : Function.Injective (p.toLinearMap.domRestrict (P.plane T.plane j x)) := by
        intro u v huv
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply hzero _ ((P.plane T.plane j x).sub_mem u.property v.property)
        exact (map_sub p _ _).trans (sub_eq_zero.mpr huv)
      rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj he,T.dim_eq hj hx] at hl
      omega
    obtain ⟨C,_,hC,hs,ht,hi⟩ := c.lex p
      (fun y hy => (T.rank_eq hj e hy).le.trans (T.rank_eq hj e hx).ge) (fun i hi y hy => CoordinateRanks.vanish (T.labels j hj x hx.1 y hy.1) e i hi) hn univ_mem
    exact ⟨C,hs.trans inter_subset_left,hC,ht.isPreconnected,.inr hi⟩

include hj in
theorem dimension_bound : dimH (T.carrier j) ≤ T.dimension j := by
  let p := ContinuousLinearMap.id ℝ (RealSpace m)
  have h := LocalSheet.projection_dimension p (a := T.dimension j) (fun _ hx => T.sheets hj hx) (by
    intro x hx
    change finrank ℝ ((P.plane T.plane j x).map LinearMap.id) = _
    rw [Submodule.map_id]
    exact T.dim_eq hj hx)
  change dimH (id '' (T.carrier j)) ≤ _ at h
  rwa [image_id] at h

include hj in
theorem open_projection (e : Fin (n+1) ↪ Fin m) (hd : n ≤ T.rank j (baseIndex e)) (U : Set (RealSpace m)) (hU : IsOpen U) :
    IsOpen (project (baseIndex e) '' ((T.carrier j) ∩ U)) := by
  let p := linearProject (baseIndex e)
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
  obtain ⟨k,⟨c⟩⟩ := T.sheets hj hx
  have ht : (P.plane T.plane j x).map p.toLinearMap = ⊤ := by
    by_contra hn
    have hh : finrank ℝ ((P.plane T.plane j x).map p.toLinearMap) < n := by
      simpa using Submodule.finrank_lt hn
    exact (hd.trans (T.rank_eq hj (baseIndex e) hx).ge).not_gt hh
  obtain ⟨C,_,_,hs,_,hc⟩ := c.opens p ht (hU.mem_nhds hu)
  exact mem_of_superset hc (image_mono hs)

include hj in
theorem base_alternative (e : Fin (n+1) ↪ Fin m) :
    dimH (project (baseIndex e) '' T.carrier j) < n ∨
      ∀ U : Set (RealSpace m), IsOpen U → IsOpen (project (baseIndex e) '' (T.carrier j ∩ U)) := by
  rcases lt_or_ge (T.rank j (baseIndex e)) n with hd | hd
  · left
    exact (LocalSheet.projection_dimension (linearProject (baseIndex e)) (fun _ hx => T.sheets hj hx)
      (fun _ hx => T.rank_eq hj (baseIndex e) hx)).trans_lt (by exact_mod_cast hd)
  · exact .inr (T.open_projection hj e hd)

end
end SharpLN.Triangular.Patch
