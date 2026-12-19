module

public import PeriodSphere.System
public import PeriodSphere.RingMaps
public import PeriodSphere.Finite

@[expose] public section

/-!
# The finite étale cover and smooth algebra over the parameter polynomial ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open MvPolynomial

abbrev SlotRing (a : ℕ) := MvPolynomial (Fin a) ℂ
abbrev SphereRing (a n : ℕ) := Equations.Quadric (SlotRing a) n

def yGen (a n : ℕ) := Equations.generator (Equations.sphereRel (SlotRing a) n)

def baseValue (a n : ℕ) : Label a n → SphereRing a n :=
  Sum.elim (fun i => algebraMap (SlotRing a) (SphereRing a n) (X i)) (yGen a n)

theorem half {R : Type} [CommRing R] [Algebra ℂ R] : 2 * algebraMap ℂ R (1/2) = 1 :=
  Equations.map_half (by norm_num) (algebraMap ℂ R)

namespace System

variable {a n q : ℕ} (P : System a n q)

def baseDen (j : Fin q) : SphereRing a n := aeval (baseValue a n) (P.D j)
def productDen := ∏ j, P.baseDen j

/-- The principal open subset of the relative quadric. -/
abbrev OpenRing := Localization.Away P.productDen

def den (j : Fin q) : P.OpenRing := algebraMap (SphereRing a n) P.OpenRing (P.baseDen j)

/-- Coordinate ring of the affine cover. -/
abbrev CoverRing := Equations.Extension P.den

def zGen := Equations.generator (Equations.diagonal P.den)

theorem unit_den (j : Fin q) : IsUnit (P.den j) := by
  have h : IsUnit (algebraMap (SphereRing a n) P.OpenRing P.productDen) :=
    IsLocalization.Away.algebraMap_isUnit _
  change IsUnit (algebraMap (SphereRing a n) P.OpenRing (∏ i, P.baseDen i)) at h
  rw [map_prod] at h
  exact IsUnit.prod_iff.mp h j (Finset.mem_univ _)

theorem finite : Module.Finite P.OpenRing P.CoverRing := Equations.finite_extension _ P.unit_den

theorem etale : Algebra.Etale P.OpenRing P.CoverRing := Equations.etale _ half

theorem smooth : Algebra.Smooth (SlotRing a) P.CoverRing := by
  let _ := Equations.smooth_sphere (R := SlotRing a) half n
  let _ : Algebra.Etale (SphereRing a n) P.OpenRing := Algebra.Etale.of_isLocalizationAway P.productDen
  let _ := P.etale
  let _ := Algebra.Smooth.comp (SlotRing a) (SphereRing a n) P.OpenRing
  exact Algebra.Smooth.comp (SlotRing a) P.OpenRing P.CoverRing

end System
end SharpPeriods.Sphere
