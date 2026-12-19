module

public import PeriodCycles.Approximation
public import PeriodCycles.Subdivision

@[expose] public section

/-!
# Finite coordinates for relative cycles

All ordered vertex lists are allowed, including
degeneracies. The number of generators in degree n
is bounded by the number of vertices to the power n+1.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

open scoped Classical

variable {V α : Type} [Fintype V] {A : Set (Vector V)} {n : ℕ}

def vertexList (σ : pieces A n) : Fin (n+1) → V := σ.property.choose

theorem vertexList_eq (σ : pieces A n) : affine (vertex ∘ vertexList σ) = (incl A).comp σ.val :=
  σ.property.choose_spec

theorem vertexList_inj : Function.Injective (vertexList (A := A) (n := n)) := by
  intro σ τ he
  have h : (incl A).comp σ.val = (incl A).comp τ.val := by rw [← vertexList_eq,← vertexList_eq,he]
  apply Subtype.ext
  ext x : 1
  exact Subtype.ext (DFunLike.congr_fun h x)

instance piecesFinite (A : Set (Vector V)) (n : ℕ) : Fintype (pieces A n) :=
  Fintype.ofInjective vertexList vertexList_inj

theorem card_pieces (A : Set (Vector V)) (n : ℕ) :
    Fintype.card (pieces A n) ≤ (Fintype.card V)^(n+1) := by
  simpa using Fintype.card_le_of_injective (vertexList (A := A) (n := n)) vertexList_inj

theorem pieces_face {σ : Simp A (n+1)} (h : σ ∈ pieces A (n+1)) (i : Fin (n+2)) :
    face σ i ∈ pieces A n := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v ∘ i.succAbove,(affine_face (vertex ∘ v) i).symm.trans (congrArg (fun f => face f i) hv)⟩

theorem pieces_boundary {c : Chain A (n+1)} (h : c ∈ supports (pieces A (n+1))) :
    boundary A n c ∈ supports (pieces A n) :=
  boundary_support (fun _ hσ i => pieces_face hσ i) h

/-- Include the coefficient space on a finite set of
simplices in the space of all singular chains. -/
def matrix (S : Set α) [Fintype S] : (S → ℂ) →ₗ[ℂ] Free α :=
  (push (Subtype.val : S → α)).comp (Finsupp.linearEquivFunOnFinite ℂ ℂ S).symm.toLinearMap

def extract (S : Set α) : Free α →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i => Finsupp.lapply i.val

theorem matrix_apply (S : Set α) [Fintype S] (v : S → ℂ) :
    matrix S v = ∑ i : S, v i • atom i.val := by
  simp [matrix,push,atom,Finsupp.mapDomain_fintype]

theorem matrix_supported (S : Set α) [Fintype S] (v : S → ℂ) : matrix S v ∈ supports S := by
  rw [matrix_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (supported_atom i.property))

theorem matrix_extract {S : Set α} [Fintype S] {c : Free α} (h : c ∈ supports S) :
    matrix S (extract S c) = c := by
  ext i
  by_cases hi : i ∈ S
  · let j : S := ⟨i,hi⟩
    simp only [matrix,LinearMap.comp_apply,push,Finsupp.lmapDomain_apply]
    rw [show i = j.val from rfl,Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
    simp [extract]
  · have hz (u : Free α) (hu : u ∈ supports S) : u i = 0 :=
      not_ne_iff.mp (fun h' => hi (hu (Finsupp.mem_support_iff.mpr h')))
    rw [hz _ (matrix_supported _ _),hz _ h]

abbrev simplicial (A Z : Set (Vector V)) (n : ℕ) := cycles (part A Z) n (matrix (pieces A n))

theorem finite_comparison (A Z : Set (Vector V)) (hA : A ⊆ std V) (ha : Downward A) (hz : Downward Z)
    (n : ℕ) : Function.Surjective (classOf (part A Z) n (matrix (pieces A n))) := by
  apply class_surjective
  intro v
  obtain ⟨c,hc,hv⟩ := simplicial_representative A Z hA ha hz v
  exact ⟨extract _ c,by rwa [matrix_extract hc]⟩

theorem finite_core [PartialOrder V] (D E : Set V) (n : ℕ) :
    Function.Surjective (classOf (part (core D) (core E)) n (matrix (pieces (core D) n))) :=
  finite_comparison _ _ (fun _ h => h.1) (core_downward D) (core_downward E) n

/-- Finite chains in the barycentric core give all relative
classes of the union of open faces. -/
def classOnFaces (D E : Set (Face V)) (n : ℕ) :
    simplicial (core D) (core E) n →ₗ[ℂ] (singular n).obj (facePair D E) :=
  ((singular n).map (coreMap D E)).hom.comp
    (classOf (part (core D) (core E)) n (matrix (pieces (core D) n)))

theorem classOnFaces_surjective {D E : Set (Face V)}
    (h : closure (unionFaces E) ∩ unionFaces D ⊆ unionFaces E) (n : ℕ) :
    Function.Surjective (classOnFaces D E n) := by
  have := coreMap_iso h n
  exact ((ModuleCat.epi_iff_surjective ((singular n).map (coreMap D E))).mp inferInstance).comp
    (finite_core D E n)

end Chains

end SharpPeriods.Cycles
