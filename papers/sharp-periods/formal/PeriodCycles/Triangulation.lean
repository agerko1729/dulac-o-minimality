module

public import PeriodCycles.Trace
public import PeriodCycles.Comparison

@[expose] public section

/-!
# Transport in a triangulated pair

Only the homeomorphism and relative closedness
are geometric inputs here. Finite generation and the
relative comparison on singular chains are consequences.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Transport Transport.Flags Chains

open scoped Classical

variable {a n : ℕ} {X : Type} [TopologicalSpace X]

/-- One product chart identifying the pair with unions
of open faces in a finite simplex. -/
structure Triangulation (B : Bundle (RealSpace a) X) (W : Set (RealSpace a)) where
  vertices : ℕ
  domain : Set (Face (Fin vertices))
  boundary : Set (Face (Fin vertices))
  closed : closure (unionFaces boundary) ∩ unionFaces domain ⊆ unionFaces boundary
  product : Product B W
  identify : facePair domain boundary ≅ product.model

namespace Triangulation

variable {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} (T : Triangulation B W)

abbrev K := core T.domain

abbrev Z := core T.boundary

abbrev models := finitePart T.domain T.boundary

def includeCore : T.models ⟶ T.product.model := coreMap T.domain T.boundary ≫ T.identify.hom

def fiberIso (t : RealSpace a) (ht : t ∈ W) : facePair T.domain T.boundary ≅ B.fiber t :=
  T.identify.trans (T.product.pairIso t ht)

def inFiber (t : RealSpace a) (ht : t ∈ W) : T.models ⟶ B.fiber t :=
  T.includeCore ≫ (T.product.pairIso t ht).hom

theorem include_iso (n : ℕ) : IsIso ((singular n).map T.includeCore) := by
  have := coreMap_iso T.closed n
  rw [includeCore,Functor.map_comp]
  infer_instance

theorem fiber_iso (t : RealSpace a) (ht : t ∈ W) (n : ℕ) : IsIso ((singular n).map (T.inFiber t ht)) := by
  have := T.include_iso n
  rw [inFiber,Functor.map_comp]
  infer_instance

abbrev cycles (n : ℕ) := simplicial T.K T.Z n

abbrev index (n : ℕ) := terms T.K T.Z n

def count (n : ℕ) := Fintype.card (T.index n)

theorem count_le (n : ℕ) : T.count n ≤ 2*(2^T.vertices+1)^(n+1) := by
  have hv : Fintype.card (Face (Fin T.vertices)) ≤ 2^T.vertices := by
    simpa using Fintype.card_subtype_le (fun F : Finset (Fin T.vertices) => F.Nonempty)
  exact (card_terms _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) _))

def modelClass (n : ℕ) : T.cycles n →ₗ[ℂ] (singular n).obj T.product.model :=
  ((singular n).map T.includeCore).hom.comp (classOf (part T.K T.Z) n (matrix (pieces T.K n)))

theorem modelClass_surjective (n : ℕ) : Function.Surjective (T.modelClass n) := by
  have := T.include_iso n
  exact ((ModuleCat.epi_iff_surjective ((singular n).map T.includeCore)).mp inferInstance).comp
    (finite_core T.domain T.boundary n)

def numbering (n : ℕ) : T.index n ≃ Fin (T.count n) := Fintype.equivFin _

def coordinates (n : ℕ) : T.cycles n →ₗ[ℂ] (Fin (T.count n) → ℂ) :=
  LinearMap.pi (fun i => (LinearMap.proj ((T.numbering n).symm i)).comp (coeff T.K T.Z n))

theorem coordinates_injective (n : ℕ) : Function.Injective (T.coordinates n) := by
  intro x y h
  apply coeff_injective T.K T.Z n
  funext i
  have he := congrFun h (T.numbering n i)
  simpa [coordinates] using he

def values (f : RealSpace a → Simp T.K n → ℂ) (g : RealSpace a → Simp T.K n.pred → ℂ)
    (i : Fin (T.count n)) (t : RealSpace a) :=
  selections T.K T.Z n (f t) (g t) ((T.numbering n).symm i)

theorem sum (f : RealSpace a → Simp T.K n → ℂ) (g : RealSpace a → Simp T.K n.pred → ℂ)
    (x : T.cycles n) (t : RealSpace a) :
    pairing (f t) (g t) (chain T.K T.Z n x) = ∑ i, T.coordinates n x i * T.values f g i t := by
  rw [coeff_sum,← Equiv.sum_comp (T.numbering n)]
  simp [coordinates,values]

end Triangulation

end SharpPeriods.Cycles
