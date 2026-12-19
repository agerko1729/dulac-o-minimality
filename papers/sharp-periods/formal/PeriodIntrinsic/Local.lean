module

public import PeriodIntrinsic.Comparison

@[expose] public section

/-!
# Local comparisons on a common bounded arrangement of slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Counts SharpLN.Filtration

variable {a b m N j r : ℕ}

attribute [local irreducible] levelZero

def Compared : DataClass :=
  fun {_ a _ N _} Z => ∀ y ∈ Z.domain, ∃ W, Z.covers y W ∧
    ∃ (q : ℕ) (g : Fin q → RealSpace a → ℂ), Nonempty (Comparison Z.pairing W g) ∧ Scalars W g N

theorem Compared.price {Z : Branch b a m N r} (h : Compared Z) :
    Z.Price (chainCost (upper 252) N) := by
  apply Z.price (chainCost_large _ _)
  intro y hy
  obtain ⟨W,hW,q,g,he,hs⟩ := h y hy
  exact ⟨W,hW,q,g,he,fun w => hs.price Z.coordinates Z.dimension Witness.integrals_verified w Z.out⟩

theorem Compared.definable {Z : Branch b a m N r} (h : Compared Z)
    {L : Assignment} (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  apply Converse.OnPaths.graph
  apply Converse.local_comparison
  intro y hy
  obtain ⟨W,hW,q,g,he,hs⟩ := h y hy
  exact ⟨W,hW,q,g,he,fun w => hs.definable hL w Z.out⟩

def Given (j : ℕ) : DataClass := fun {_ a _ N _} Z =>
  ∃ A : Sections a Z.Space, A.Bounded N j ∧ Z.pairing = A.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ A.used

def adjust (Z : Branch b a m N r) (s : Finset (RPoly a))
    (hs : SharpLN.Delineation.ListBound s (upper (j+245) N)) : Branch b a m (upper (j+245) N) r :=
  { Z with slots := s, subdivision := hs, dimension := Z.dimension.trans (ascend _ _) }

theorem Given.compared {Z : Branch b a m N r} (h : Given j Z) :
    ∃ (s : Finset (RPoly a)) (hs : SharpLN.Delineation.ListBound s (upper (j+245) N)),
      Compared (adjust Z s hs) := by
  obtain ⟨A,hA,he,hU⟩ := h
  obtain ⟨s,hs,hw⟩ := Elementary.slot_models (F := A.frame) (B := A.bundle)
    (N := upper j N) hA.size hA.locus hA.boundary
  have hd : upper 200 (upper j N) ≤ upper (j+201) N := Forms.step 200 j N
  have hs' := hs.mono (hd.trans (up (by omega : j+201 ≤ j+245)))
  refine ⟨s,hs',fun y hy => ?_⟩
  let W := Triangulating.region s (signature s (suffix y))
  obtain ⟨T,hv,_,R,hr⟩ := hw _ (A.closed _ (hU _ hy))
  refine ⟨W ∩ A.used,?_,_,A.values T R,?_,?_⟩
  · intro z hz
    refine ⟨signature_eq.mpr ?_,hU _ hz.1⟩
    exact fun p hp => (hz.2.2 p hp).1.symm
  · change Nonempty (Comparison Z.pairing _ _)
    rw [he]
    exact ⟨A.compare T R hA.semi hr⟩
  · exact A.scalars T R (hA.widen (by omega : j ≤ j+201)) hr (hv.trans hd) hd

end SharpPeriods.Intrinsic
