module

public import PeriodCycles.Theorem

@[expose] public section

/-!
# Transport using comparisons restricted to the selected slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set CategoryTheory Transport Transport.Flags Chains

variable {X : Type} [TopologicalSpace X] {a : ℕ} {U W : Set (RealSpace a)}

def restrict {B : Bundle (RealSpace a) X} (P : Product B W) (hU : U ⊆ W) : Product B U where
  Model := P.Model
  relative := P.relative
  iso t ht := P.iso t (hU ht)
  preserves t ht := P.preserves t (hU ht)
  projection := P.projection.comp
    ⟨fun z => ⟨z.val,hU z.2.1,z.2.2⟩,continuous_subtype_val.subtype_mk _⟩
  inverse t ht := P.inverse t (hU ht)

variable {L : Pairing a X} (P : Triangulation L.bundle W)
  (f : RealSpace a → Simp P.K L.dimension → ℂ) (g : RealSpace a → Simp P.K L.dimension.pred → ℂ)

def restricted (hU : U ⊆ W) : Triangulation L.bundle U where
  vertices := P.vertices
  domain := P.domain
  boundary := P.boundary
  closed := P.closed
  product := restrict P.product hU
  identify := P.identify

def compare {v : Fin (P.count L.dimension) → RealSpace a → ℂ}
    (hv : ∀ i t, t ∈ W → v i t = P.values f g i t) (hU : U ⊆ W)
    (hf : ∀ t (ht : t ∈ U), P.Integrates t (hU ht) (f t) (g t) (L.value t)) :
    Comparison L U v :=
  (restricted P hU).compare f g (fun i t ht => hv i t (hU ht)) hf

end SharpPeriods.Forms
