module

public import PeriodTriangulation.Input
public import PeriodTriangulation.Models

@[expose] public section

/-!
# Costs for transported semialgebraic periods

The geometry depends only on the semialgebraic fiber
data. The domain degree stays unscaled in the sharp
filtration, including for cuts given by quantified formulas.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {b a m N r : ℕ}

def Embedded : DataClass :=
  fun {_ _ _ N _} Z => ∃ A : Input Z.pairing N, ∀ y ∈ Z.domain, suffix y ∈ A.valid

def withSlots (Z : Branch b a m N r) (s : Finset (RPoly a))
    (h : SharpLN.Delineation.ListBound s (geometry N)) : Branch b a m (geometry N) r :=
  { Z with slots := s, subdivision := h, dimension := Z.dimension.trans (geometry_large N) }

theorem Embedded.triangulated {Z : Branch b a m N r} (h : Embedded Z) :
    ∃ (s : Finset (RPoly a)) (hs : SharpLN.Delineation.ListBound s (geometry N)),
      Cycles.Triangulated (withSlots Z s hs) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨s,hs,h⟩ := models A.size A.locus A.boundary A.guard A.closed
  refine ⟨s,hs,fun y hy => ?_⟩
  let W := region s (signature s (suffix y))
  obtain ⟨hW,T,hv,_,R,hR⟩ := h _ (hA y hy)
  refine ⟨W,?_,⟨A.onChart hW (geometry_large N) T hv R hR⟩⟩
  intro z hz
  apply signature_eq.mpr
  exact fun p hp => (hz.2.2 p hp).1.symm

def format (P : ℕ → ℕ) := chainCost P ∘ faceSize ∘ geometry

theorem format_primrec {P : ℕ → ℕ} (h : Primrec P) : Primrec (format P) :=
  (chainCost_primrec h).comp (faceSize_primrec.comp geometry_primrec)

theorem format_mono {P : ℕ → ℕ} (h : Monotone P) : Monotone (format P) :=
  (chainCost_mono h).comp (faceSize_mono.comp geometry_mono)

theorem format_large (P : ℕ → ℕ) (N : ℕ) : N+1 ≤ format P N := by
  have h := geometry_large N
  have h' := faceSize_large (geometry N)
  exact (by omega : N+1 ≤ faceSize (geometry N)+1) |>.trans (chainCost_large _ _)

theorem Embedded.price {Z : Branch b a m N r} (h : Embedded Z)
    {P : ℕ → ℕ} (hp : IntegralBound P) : Z.Price (format P N) := by
  obtain ⟨_,_,h'⟩ := h.triangulated
  exact h'.price hp

theorem periods {P : ℕ → ℕ} (hp : Primrec P) (hm : Monotone P) (hP : IntegralBound P) :
    Conclusion Embedded (format P) :=
  conclusion (format_primrec hp) (format_mono hm) (format_large P) (fun _ _ _ _ _ _ h => h.price hP)

def Claims : Prop :=
  ∀ W, Primrec W → Monotone W → WeightedBound W → Conclusion Embedded (format (integralPrice W))

theorem periods_verified : Claims :=
  fun _ hp hm h => periods (integralPrice_primrec hp) (integralPrice_mono hm) h.integral


end SharpPeriods.Triangulating
