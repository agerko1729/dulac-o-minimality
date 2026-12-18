module

public import SharpLN.PermutedGaps
public import SharpLN.WallEnvelopes

@[expose] public section

/-!
# Boundary walls from strata of a source (§8.1)

Low base rank makes the whole base projection null.
In full base rank, remove only the projection of the
missing frontier. Relative openness then gives persistence
of every wall height.
-/

namespace SharpLN.Presentation

open LN Filtration Set MeasureTheory

set_option autoImplicit false

noncomputable section

variable {n m F D : ℕ} {R : Blocks} {E : ℕ → ℕ}

def baseIndex (e : Fin (n+1) ↪ Fin m) := (left n 1).trans e

theorem project_baseIndex (e : Fin (n+1) ↪ Fin m) (x : RealSpace m) :
    project (baseIndex e) x = Fin.init (project e x) := rfl

/-- The data needed on the possible exceptional strata
for the projection of an independent graph product. -/
structure WallStratum (R : Blocks) (e : Fin (n+1) ↪ Fin m) (F D : ℕ) where
  K : Compact m
  f : RealSpace m → ℝ
  source : sources R m (K : Set (RealSpace m)) F D
  levels : LevelCosts f D
  dim : dimH (patch K f) ≤ n
  base : dimH (project (baseIndex e) '' patch K f) < n ∨
    ∀ U : Set (RealSpace m), IsOpen U → IsOpen (project (baseIndex e) '' (patch K f ∩ U))

def patchDegree (E : ℕ → ℕ) (F D : ℕ) :=
  let d := fullDegree E F (D+D)
  d+(d+D+2)^(E F+2)

namespace WallStratum

variable {e : Fin (n+1) ↪ Fin m} (P : WallStratum R e F D)

def carrier := patch P.K P.f

def wall := projectSet e (patchClosure P.K P.f)

def support := projectSet (baseIndex e) (patchClosure P.K P.f)

def missing := projectSet (baseIndex e) (patchGap P.K P.f P.levels.continuous)

theorem support_persist : Persistent P.wall P.support := by
  rintro _ _ _ ⟨⟨_,⟨⟨y,hy,rfl⟩,_⟩,rfl⟩,h⟩
  exact (h ⟨y,hy,rfl⟩).elim

theorem missing_persist (ho : ∀ U : Set (RealSpace m), IsOpen U →
    IsOpen (project (baseIndex e) '' (P.carrier ∩ U))) : Persistent P.wall P.missing := by
  rintro V hv _ ⟨⟨_,⟨⟨x,hx,rfl⟩,hV⟩,rfl⟩,h⟩
  have hp : x ∈ P.carrier := by
    by_contra hn
    apply h
    refine ⟨x,?_,rfl⟩
    change x ∈ (patchGap P.K P.f P.levels.continuous : Set (RealSpace m))
    rw [patchGap_eq]
    exact ⟨hx,hn⟩
  let T := (fun z : RealSpace m => z (e (Fin.last n))) ⁻¹' V
  have ht := ho T (hv.preimage (continuous_apply _))
  have hs : project (baseIndex e) '' (P.carrier ∩ T) ⊆ stripBase P.wall V := by
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    exact ⟨project e z,⟨⟨z,subset_closure hz,rfl⟩,hz'⟩,rfl⟩
  exact interior_maximal hs ht ⟨x,⟨hp,hV⟩,rfl⟩

theorem envelope (src : SourceEstimate R E) (hb : P.carrier ⊆ project e ⁻¹' Icc 0 1) :
    Nonempty (WallEnvelope R (project e '' P.carrier) F (patchDegree E F D)) := by
  have hc := src.patch_closure P.source P.levels
  have hd := src.patch_frontier P.source P.levels
  have hb' := closure_minimal hb (isClosed_Icc.preimage (continuous_project e))
  have hw : (P.wall : Set (RealSpace (n+1))) ⊆ Icc 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hb' hx
  have hz : (P.support : Set (RealSpace n)) ⊆ Icc 0 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨fun i => (hb' hx).1 i.castSucc,fun i => (hb' hx).2 i.castSucc⟩
  have hw' : P.wall ∈ family (sources R) (n+1) F (patchDegree E F D) :=
    family_mono le_rfl (Nat.le_add_right _ _) (family_projection hc _)
  have hn : volume (P.wall : Set (RealSpace (n+1))) = 0 := by
    apply src.patch_thin P.source P.levels e
    exact ((differentiable_project e).differentiableOn.dimH_image_le.trans P.dim).trans_lt
      (by exact_mod_cast (show n < n+1 by omega))
  rcases P.base with hb | hb
  · exact ⟨⟨P.wall,P.support,image_mono subset_closure,hw,hz,hw',
      family_mono le_rfl (Nat.le_add_right _ _) (family_projection hc _),hn,
      src.patch_thin P.source P.levels _ hb,P.support_persist⟩⟩
  · have hs : (P.missing : Set (RealSpace n)) ⊆ P.support := image_mono inter_subset_left
    exact ⟨⟨P.wall,P.missing,image_mono subset_closure,hw,hs.trans hz,hw',
      family_mono le_rfl (Nat.le_add_left _ _) (family_projection hd _),hn,
      src.patch_gap_null P.source P.levels _ P.dim,P.missing_persist hb⟩⟩

end WallStratum

end

end SharpLN.Presentation
