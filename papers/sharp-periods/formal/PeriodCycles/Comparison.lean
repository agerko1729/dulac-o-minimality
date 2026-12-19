module

public import PeriodCycles.Continuation
public import PeriodCycles.Combination

@[expose] public section

/-!
# Changing representatives once on each branch piece

The geometric comparison data identify a space of relative
cycles of a finite model and compute the pairing on transported
simplicial representatives. No graph hypothesis on a branch
or a chosen class appears here.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open SharpLN.LN Set MeasureTheory CategoryTheory Boxes Transport
open SharpLN.SmoothSA (Pol)
open SharpLN.Delineation (region)

variable {a b q m N A : ℕ} {X : Type} [TopologicalSpace X]
  {L : Pairing a X} {W : Set (RealSpace a)}

/-- The coordinates include the negative of the boundary chain.
The finite comparison map needs to be surjective only on the
model fiber. No splitting or choice of a homology basis is needed. -/
structure Comparison (L : Pairing a X) (W : Set (RealSpace a))
    (g : Fin q → RealSpace a → ℂ) where
  product : Product L.bundle W
  cycles : Submodule ℂ (Fin q → ℂ)
  classOf : cycles →ₗ[ℂ] (singular L.dimension).obj product.model
  spanning : Function.Surjective classOf
  integral : ∀ (c : cycles) t (ht : t ∈ W),
    L.value t ((singular L.dimension).map (product.pairIso t ht).hom (classOf c)) =
      ∑ i, c.val i * g i t

namespace Comparison

variable {g : Fin q → RealSpace a → ℂ} (R : Comparison L W g)

include R

/-- A single representative works at the endpoints of all
paths inside the product, for any transported class. -/
theorem constant_chain (y : RealSpace (b+a)) (hy : suffix y ∈ W) (c : L.cycle y) :
    ∃ w : Fin q → ℂ, ∀ z (γ : Path y z), (∀ i, suffix (γ i) ∈ W) →
      ∀ d, L.Follows γ c d → L.value (suffix z) d = ∑ i, w i * g i (suffix z) := by
  obtain ⟨e,he⟩ := R.spanning ((singular L.dimension).map (R.product.pairIso _ hy).inv c)
  refine ⟨e.val,fun z γ hγ d hd => ?_⟩
  have hz : suffix z ∈ W := by simpa using hγ 1
  have hh := R.product.endpoint (γ.map continuous_suffix) hγ hy hz hd
  rw [hh,← he]
  exact R.integral e _ hz

end Comparison

variable {ι : Type*} {U : Set (RealSpace (b+a))} {l : RealSpace (b+a) → ι}
  {f : RealSpace (b+a) → ℂ} {p : Finset (Pol a)}

/-- Only the fixed slot arrangement has a geometric cost.
Products and their comparison data may be restricted further
to the slots actually attained along a branch piece. -/
theorem pathwise (h : L.Continuation U l f) (out : Fin m → ℂ →L[ℝ] ℝ)
    (hR : ∀ y ∈ U, ∃ W, (∀ z ∈ branchPiece U l p y, suffix z ∈ W) ∧
      ∃ (q : ℕ) (g : Fin q → RealSpace a → ℂ), Nonempty (Comparison L W g) ∧
        ∀ w : Fin q → ℂ, GraphOn W (fun t r => out r (∑ i, w i * g i t)) (A-b) A) :
    Pathwise A U l p (fun z v => v = fun r => out r (f z)) := by
  intro y hy
  obtain ⟨W,hW,q,g,⟨R⟩,hG⟩ := hR y hy
  obtain ⟨c,hc⟩ := h y hy
  have hyW := hW y ⟨hy,rfl,SharpLN.Delineation.reg_refl _ _⟩
  obtain ⟨w,hw⟩ := R.constant_chain y hyW c
  obtain ⟨E,hE,hv⟩ := hG w
  refine ⟨E,hE,?_⟩
  rintro z ⟨γ,hγ⟩ v
  obtain ⟨d,hd,he⟩ := hc z γ (fun i => ⟨(hγ i).1,(hγ i).2.1⟩)
  have hp : ∀ i, suffix (γ i) ∈ W := fun i => hW _ (hγ i)
  have hz : suffix z ∈ W := by simpa using hp 1
  simp only [hv _ hz,← he,hw z γ hp d hd]

/-- One compatible finite family on the specified slot set.
This is a geometric input without any expression costs. -/
structure ChainCharts (L : Pairing a X) (W : Set (RealSpace a)) (N : ℕ) where
  count : ℕ
  count_le : count ≤ N
  moments : Fin count → Moment W N
  comparison : Comparison L W (fun i => (moments i).value)

end SharpPeriods.Cycles
