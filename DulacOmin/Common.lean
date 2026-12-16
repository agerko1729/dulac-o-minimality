module

public import DulacOmin.Individual
public import DulacOmin.Polycycle
public import DulacOmin.FirstOrder
public import DulacOmin.Selection
public import DulacOmin.FamiliesLocal
public import DulacOmin.FamiliesSource
public import DulacOmin.ReturnCycles
public import DulacOmin.IndexDomains

@[expose] public section

/-! # The common structure and the two main theorems -/

noncomputable section
open Set Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge

namespace DulacOmin

set_option autoImplicit false
local notation "Lx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "Ly" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The same atom class works for all fields, degrees and parameter dimensions. -/
structure Common (T : Set Atom) : Prop where
  expands : ExpandsRanExp T
  minimal : OMinimal T
  individual : ∀ (X : Plane → Plane) (o : Plane), SaddleOrNode X o → IndividualPassage T X o
  families : ∀ (n : ℕ) (P Q : JointPoly n) (a : Fin n → ℝ) (o : Plane),
    SaddleOrNode (fun y => jointField P Q (a,y)) o → Cone.LocalPassage T (jointField P Q) a o
  monotone : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane} {H : Set (A × Plane)},
    PolynomialFamily d V → DefMap T univ V → Definable T H →
    Definable T (Cone.mono V H Lx) ∧ Definable T (Cone.mono V H Ly)
  firstReturns : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane} {W H : Set (A × Plane)},
    PolynomialFamily d V → DefMap T univ V → Definable T W → Definable T H →
    (∀ a, IsPreconnected (sliceAt W a)) → (∀ a, Disjoint (sliceAt H a) (sliceAt W a)) →
    Definable T (Returns.returns V W H) ∧ Definable T (Returns.markedReturns V W H)
  periodic : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane}, PolynomialFamily d V → DefMap T univ V →
    Definable T (Returns.periodicPairs V) ∧ Definable T (Returns.cyclePairs V)
  indexDomains : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {d : ℕ} {V : A × Plane → Plane} {G H : Set (A × Plane)},
    PolynomialFamily d V → DefMap T univ V → Definable T G →
    (∀ a, IsOpen (Cone.fibre G a)) →
    (∀ a, (Cone.fibre G a).Nonempty → SimplyConnectedSpace (Cone.fibre G a)) →
    Definable T H → H ⊆ G →
    Definable T {a | Index.Nonpositive (fun z => V (a,z)) (Cone.fibre G a)} ∧
      Definable T (Cone.reach V (Index.region V G H)) ∧
      ∀ S, Definable T S → Definable T (Cone.hits V (Index.region V G H) S)

variable {T : Set Atom}

theorem squarePassage (ht : Tests T) (hs : Supply T) : SquarePassage T := by
  have hc : Monotone.FamilyComponents T := by
    intro X _ _ _ S hS
    exact family_components ht hS
  have hd : Monotone.DifferentiableChoice T := by
    intro X _ _ _ S hS hi
    exact differentiable_choice ht hS hi
  intro A _ _ _ d V H hp hv hh hU
  exact squarePassage_of_supply hs hc hd (component_theorem ht) hp hv hh hU

theorem common_of_tests (ht : Tests T) (hs : Supply T) : Common T := by
  have hm : SquarePassage T := squarePassage ht hs
  have hb : Returns.PlanarBound T := by
    intro X _ _ _ S hS
    exact family_bound ht hS
  refine ⟨expandsRanExp T, oMinimal ht, fun _ _ hx => individual_of_supply hs hx,
    fun _ P Q _ _ hx => Cone.local_polynomial hm P Q hx.simple, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _ d V H hp hv hh
    exact ⟨hm.monoX hp hv hh, hm.monoY hp hv hh⟩
  · intro A _ _ _ d V W H hp hv hw hh hc hd
    have hmark := Returns.marks_definable hm hb hp hv hw hh hc hd
    exact ⟨Returns.returns_definable_of_marks hmark,hmark⟩
  · intro A _ _ _ d V hp hv
    exact ⟨Returns.periodic_definable hm hb hp hv, Returns.cycles_definable hm hb hp hv⟩
  · intro A _ _ _ d V G H hp hv hg ho hs' hh hsub
    exact Index.index_domains (component_theorem ht) hm hb hp hv hg ho hs' hh hsub

end DulacOmin
