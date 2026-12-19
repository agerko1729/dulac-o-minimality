module

public import PeriodCycles.Homology
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

/-!
# Relative homology under absolute equivalences

Use the short exact sequence of singular chain complexes.
A map inducing isomorphisms on the space and the subspace
also induces isomorphisms on the relative groups.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set AlgebraicTopology HomologicalComplex

namespace Transport

abbrev Scalars := ModuleCat.of ℂ ℂ

abbrev absolute : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℂ) ℕ :=
  (singularChainComplexFunctor _).obj Scalars

def shortMap {A B : SSetPair.{0}} (f : A ⟶ B) :
    A.chainComplexShortComplex Scalars ⟶ B.chainComplexShortComplex Scalars where
  τ₁ := SSet.chainComplexMap f.hom.left Scalars
  τ₂ := SSet.chainComplexMap f.hom.right Scalars
  τ₃ := SSetPair.chainComplexMap f Scalars
  comm₁₂ := ((SSetPair.chainComplexFunctorLeftToRight _).app Scalars).naturality f
  comm₂₃ := ((SSetPair.chainComplexFunctorπ _).app Scalars).naturality f

theorem pair_iso {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (ha : QuasiIso (absolute.map f.hom.left)) (hb : QuasiIso (absolute.map f.hom.right)) :
    IsIso ((singular n).map f) := by
  have : QuasiIso (SSetPair.chainComplexMap (singularPairs.map f) Scalars) :=
    HomologySequence.quasiIso_τ₃ (shortMap (singularPairs.map f))
      ((singularPair P).shortExact_chainComplexShortComplex Scalars)
      ((singularPair Q).shortExact_chainComplexShortComplex Scalars) ha hb
  exact inferInstanceAs (IsIso (homologyMap (SSetPair.chainComplexMap (singularPairs.map f) Scalars) n))

theorem absolute_iso {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : TopCat.Homotopy (f ≫ g) (𝟙 X)) (k : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso (absolute.map f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨homologyMap (absolute.map g) n,?_,?_⟩⟩
  · rw [← homologyMap_comp,← Functor.map_comp]
    exact (h.congr_homologyMap_singularChainComplexFunctor Scalars n).trans (by simp)
  · rw [← homologyMap_comp,← Functor.map_comp]
    exact (k.congr_homologyMap_singularChainComplexFunctor Scalars n).trans (by simp)

/-- A homotopy equivalence of topological pairs induces an
isomorphism in each relative singular homology group. -/
theorem homotopy_iso {P Q : TopPair.{0}} (f : P ⟶ Q) (g : Q ⟶ P)
    (h : TopPair.Homotopy (f ≫ g) (𝟙 P)) (k : TopPair.Homotopy (g ≫ f) (𝟙 Q)) (n : ℕ) :
    IsIso ((singular n).map f) :=
  pair_iso f n (absolute_iso _ g.hom.left h.snd k.snd) (absolute_iso _ g.hom.right h.fst k.fst)

end Transport

end SharpPeriods.Cycles
