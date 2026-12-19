module

public import SharpLN.SheetLex
public import SharpLN.ProjectionStrata

@[expose] public section

/-!
# Constant tangent ranks on graph products (§§6 and 8.1)

A source stratum may be discarded if its dimension exceeds
the base arity. At every point of that stratum one can
either project onto a neighborhood or improve the fiber
extremum. On the retained strata the base rank determines
which projection of the frontier must be removed.
-/

namespace SharpLN.Presentation

open LN Set Module Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {m n F D : ℕ} {R : Blocks}

def linearProject (e : Fin n ↪ Fin m) : RealSpace m →L[ℝ] RealSpace n :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (e i))

structure RankStratum (R : Blocks) (e : Fin (n+1) ↪ Fin m) (F D : ℕ) where
  K : Compact m
  f : RealSpace m → ℝ
  source : sources R m (K : Set (RealSpace m)) F D
  levels : LevelCosts f D
  plane : RealSpace m → Submodule ℝ (RealSpace m)
  dim : ℕ
  target : ℕ
  base : ℕ
  charts : ∀ x ∈ patch K f, ∃ k, Nonempty (LocalSheet (patch K f) plane k x)
  dim_eq : ∀ x ∈ patch K f, finrank ℝ (plane x) = dim
  target_eq : ∀ x ∈ patch K f, finrank ℝ ((plane x).map (linearProject e).toLinearMap) = target
  base_eq : ∀ x ∈ patch K f, finrank ℝ ((plane x).map (linearProject (baseIndex e)).toLinearMap) = base
  labels : ∀ x ∈ patch K f, ∀ i, (∀ v ∈ plane x, project e v = 0 → v i = 0) →
    ∀ y ∈ patch K f, ∀ v ∈ plane y, project e v = 0 → v i = 0

namespace RankStratum

variable {e : Fin (n+1) ↪ Fin m} (P : RankStratum R e F D)

def carrier := patch P.K P.f

theorem regular (hd : n < P.dim) {x : RealSpace m} (hx : x ∈ P.carrier) :
    RegularLift P.carrier e x := by
  obtain ⟨k,⟨c⟩⟩ := P.charts x hx
  let p := linearProject e
  by_cases h : (P.plane x).map p.toLinearMap = ⊤
  · obtain ⟨C,_,hC,hs,ht,hi⟩ := c.opens p h univ_mem
    exact ⟨C,hs.trans inter_subset_left,hC,ht.isPreconnected,.inl (mem_interior_iff_mem_nhds.mpr hi)⟩
  · have hl : finrank ℝ ((P.plane x).map p.toLinearMap) < n+1 := by
      simpa using Submodule.finrank_lt h
    have hn : ∃ v ∈ P.plane x, p v = 0 ∧ v ≠ 0 := by
      by_contra! hzero
      have he : Function.Injective (p.toLinearMap.domRestrict (P.plane x)) := by
        intro u v huv
        apply Subtype.ext
        apply sub_eq_zero.mp
        apply hzero _ ((P.plane x).sub_mem u.property v.property)
        exact (map_sub p _ _).trans (sub_eq_zero.mpr huv)
      rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj he,P.dim_eq x hx] at hl
      omega
    obtain ⟨C,_,hC,hs,ht,hi⟩ := c.lex p
      (fun y hy => (P.target_eq y hy).le.trans (P.target_eq x hx).ge) (P.labels x hx) hn univ_mem
    exact ⟨C,hs.trans inter_subset_left,hC,ht.isPreconnected,.inr hi⟩

theorem dimension : dimH P.carrier ≤ P.dim := by
  let p := ContinuousLinearMap.id ℝ (RealSpace m)
  have h := LocalSheet.projection_dimension p (a := P.dim) P.charts (by
    intro x hx
    change finrank ℝ ((P.plane x).map LinearMap.id) = _
    rw [Submodule.map_id]
    exact P.dim_eq x hx)
  change dimH (id '' P.carrier) ≤ _ at h
  rwa [image_id] at h

theorem open_projection (hd : n ≤ P.base) (U : Set (RealSpace m)) (hU : IsOpen U) :
    IsOpen (project (baseIndex e) '' (P.carrier ∩ U)) := by
  let p := linearProject (baseIndex e)
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
  obtain ⟨k,⟨c⟩⟩ := P.charts x hx
  have ht : (P.plane x).map p.toLinearMap = ⊤ := by
    by_contra hn
    have hh : finrank ℝ ((P.plane x).map p.toLinearMap) < n := by
      simpa using Submodule.finrank_lt hn
    exact (hd.trans (P.base_eq x hx).ge).not_gt hh
  obtain ⟨C,_,_,hs,_,hc⟩ := c.opens p ht (hU.mem_nhds hu)
  exact mem_of_superset hc (image_mono hs)

def stratum (hd : P.dim ≤ n) : WallStratum R e F D where
  K := P.K
  f := P.f
  source := P.source
  levels := P.levels
  dim := P.dimension.trans (by exact_mod_cast hd)
  base := by
    rcases lt_or_ge P.base n with h | h
    · left
      exact (LocalSheet.projection_dimension (linearProject (baseIndex e)) P.charts
        P.base_eq).trans_lt (by exact_mod_cast h)
    · exact .inr (P.open_projection h)

end RankStratum

/-- A smooth cover with uniform ranks and labels. -/
def RankStrata (R : Blocks) (U V : ℕ → ℕ) : Prop :=
  ∀ n m F D (S : Compact m), sources R m (S : Set (RealSpace m)) F D →
    ∀ e : Fin (n+1) ↪ Fin m,
      ∃ s : Finset (RankStratum R e (U F) ((D+2)^V F)), s.card ≤ (D+2)^V F ∧
        (S : Set (RealSpace m)) = ⋃ P ∈ s, P.carrier

theorem RankStrata.projections {U V : ℕ → ℕ} (h : RankStrata R U V) : ProjectionStrata R U V := by
  classical
  intro n m F D S hs e
  obtain ⟨s,hc,he⟩ := h n m F D S hs e
  have hi (P) (hP : P ∈ s) : P.carrier ⊆ S := by
    rw [he]
    exact fun _ hx => mem_iUnion₂.mpr ⟨P,hP,hx⟩
  let t := s.filter (fun P => P.dim ≤ n)
  let g (P : t) := P.val.stratum (Finset.mem_filter.mp P.property).2
  refine ⟨t.attach.image g,Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans hc
  · intro Q hQ
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp hQ
    exact hi P.val (Finset.mem_filter.mp P.property).1
  · intro x hx
    have hx' : x ∈ ⋃ P ∈ s, P.carrier := he ▸ hx
    obtain ⟨P,hP,hxP⟩ := mem_iUnion₂.mp hx'
    rcases lt_or_ge n P.dim with hd | hd
    · exact .inl ((P.regular hd hxP).mono (hi P hP))
    · let Q : t := ⟨P,Finset.mem_filter.mpr ⟨hP,hd⟩⟩
      exact .inr ⟨g Q,Finset.mem_image_of_mem _ (Finset.mem_attach _ _),hxP⟩

end

end SharpLN.Presentation
