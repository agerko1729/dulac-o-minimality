module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-!
# Relative singular homology of topological pairs

Apply Mathlib's relative simplicial homology functor to
the singular simplicial sets of the two spaces. Transport
will be an equality in the homology of the pullback pair.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set

namespace Transport

abbrev singularPair (P : TopPair.{0}) : SSetPair.{0} := by
  have : Mono P.hom := (TopCat.mono_iff_injective _).mpr (TopPair.isEmbedding_map P).injective
  exact SSetPair.of (TopCat.toSSet.map P.hom)

def singularPairs : TopPair.{0} ⥤ SSetPair.{0} where
  obj := singularPair
  map {X Y} f := SSetPair.homMk (TopCat.toSSet.map f.hom.left) (TopCat.toSSet.map f.hom.right) (by
    change TopCat.toSSet.map _ ≫ TopCat.toSSet.map Y.hom = TopCat.toSSet.map X.hom ≫ TopCat.toSSet.map _
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg TopCat.toSSet.map f.hom.w)
  map_id _ := MorphismProperty.Arrow.Hom.ext (TopCat.toSSet.map_id _) (TopCat.toSSet.map_id _)
  map_comp _ _ := MorphismProperty.Arrow.Hom.ext (TopCat.toSSet.map_comp _ _) (TopCat.toSSet.map_comp _ _)

def singular (n : ℕ) : TopPair.{0} ⥤ ModuleCat.{0} ℂ :=
  singularPairs ⋙ SSetPair.homologyFunctor (ModuleCat.of ℂ ℂ) n

/-- Relative maps induced by continuous maps of spaces
preserving the specified subsets. -/
abbrev pair {X : Type} [TopologicalSpace X] (A : Set X) : TopPair :=
  TopPair.ofSubset (X := TopCat.of X) A

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

def ofMap (f : C(X,Y)) (h : MapsTo f A B) : pair A ⟶ pair B :=
  TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun (x : A) => ⟨f x,h x.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

theorem pair_ext {P Q : TopPair.{0}} {f g : P ⟶ Q} (h : f.hom.right = g.hom.right) : f = g := by
  have : Mono Q.hom := (TopCat.mono_iff_injective _).mpr (TopPair.isEmbedding_map Q).injective
  refine MorphismProperty.Arrow.Hom.ext ?_ h
  apply (cancel_mono Q.hom).mp
  exact f.hom.w.trans ((congrArg (fun v => P.hom ≫ v) h).trans g.hom.w.symm)

def ofHomeomorph (e : X ≃ₜ Y) (h : ∀ x, x ∈ A ↔ e x ∈ B) : pair A ≅ pair B where
  hom := ofMap ⟨e,e.continuous⟩ (fun x hx => (h x).mp hx)
  inv := ofMap ⟨e.symm,e.symm.continuous⟩ (fun y hy => (h _).mpr (by simpa using hy))
  hom_inv_id := by apply pair_ext; ext x; exact e.symm_apply_apply x
  inv_hom_id := by apply pair_ext; ext x; exact e.apply_symm_apply x

end Transport


end SharpPeriods.Cycles
