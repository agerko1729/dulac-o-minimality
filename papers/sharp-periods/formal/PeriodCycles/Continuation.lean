module

public import PeriodCycles.Path
public import PeriodDomains.Fibers

@[expose] public section

/-!
# Scalar continuation versus flat sections

We allow monodromy of the class. Classes reached by a
finite sequence of paths from the initial class need only
give the same scalar at their common endpoint.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Boxes Transport

variable {b a : ℕ} {X : Type} [TopologicalSpace X]

/-- A relative family and its fiberwise linear pairing. -/
structure Pairing (a : ℕ) (X : Type) [TopologicalSpace X] where
  bundle : Bundle (RealSpace a) X
  dimension : ℕ
  value : ∀ t, (singular dimension).obj (bundle.fiber t) →ₗ[ℂ] ℂ

namespace Pairing

variable (L : Pairing a X) {ι : Type*} (U : Set (RealSpace (b+a))) (l : RealSpace (b+a) → ι)

abbrev cycle (y : RealSpace (b+a)) := (singular L.dimension).obj (L.bundle.fiber (suffix y))

def Allowed {y z : RealSpace (b+a)} (γ : Path y z) : Prop :=
  ∀ i, γ i ∈ U ∧ l (γ i) = l y

def Follows {y z : RealSpace (b+a)} (γ : Path y z) (c : L.cycle y) (c' : L.cycle z) : Prop :=
  L.bundle.Travels (γ.map continuous_suffix) (singular L.dimension) c c'

/-- Transport a relative homology class along the successive
paths of a piecewise continuation. -/
inductive Reached (y : RealSpace (b+a)) (c : L.cycle y) :
    (z : RealSpace (b+a)) → L.cycle z → Prop
  | start : Reached y c y c
  | step {z w} {d : L.cycle z} {e : L.cycle w} (h : Reached y c z d)
      (γ : Path z w) (hγ : Allowed U l γ) (hc : L.Follows γ d e) : Reached y c w e

/-- Existence of continuation. -/
def Lifts : Prop :=
  ∀ y z (γ : Path y z), Allowed U l γ → ∀ c : L.cycle y, ∃ c', L.Follows γ c c'

/-- One initial class on each branch. The scalar pairing,
unlike the transported class itself, is independent of the
choice of path. -/
def Initial (f : RealSpace (b+a) → ℂ) : Prop :=
  ∀ z ∈ U, ∃ y ∈ U, (∃ γ : Path y z, Allowed U l γ) ∧
    ∃ c : L.cycle y, ∀ w d, L.Reached U l y c w d → L.value (suffix w) d = f w

/-- Local choice of a class whose continuations give the
prescribed scalar. -/
def Continuation (f : RealSpace (b+a) → ℂ) : Prop :=
  ∀ y ∈ U, ∃ c : L.cycle y, ∀ z (γ : Path y z), Allowed U l γ →
    ∃ d, L.Follows γ c d ∧ L.value (suffix z) d = f z

variable {L U l} {f : RealSpace (b+a) → ℂ}

theorem Initial.continuation (h : L.Initial U l f) (hl : L.Lifts U l) : L.Continuation U l f := by
  intro y hy
  obtain ⟨w,_,⟨γ,hγ⟩,e,he⟩ := h y hy
  obtain ⟨c,hc⟩ := hl w y γ hγ e
  refine ⟨c,fun z path hp => ?_⟩
  obtain ⟨d,hd⟩ := hl y z path hp c
  exact ⟨d,hd,he z d ((Reached.start.step γ hγ hc).step path hp hd)⟩

/-- Arbitrary flat sections supply continuation as well. -/
theorem flat_continuation (c : ∀ y, L.cycle y)
    (hc : ∀ y z (γ : Path y z), Allowed U l γ → L.Follows γ (c y) (c z))
    (hv : ∀ y ∈ U, L.value (suffix y) (c y) = f y) :
    L.Continuation U l f := by
  intro y _
  refine ⟨c y,fun z γ hγ => ⟨c z,hc y z γ hγ,hv z ?_⟩⟩
  simpa using (hγ 1).1

end Pairing

end SharpPeriods.Cycles
