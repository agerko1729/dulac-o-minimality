module

public import PeriodBridge.Compact
public import PeriodGKZ.Theorem
public import PeriodNil.GKZ
public import PeriodAlteration.Cost

@[expose] public section

/-!
# Global nilpotence of a bounded system for the actual weighted volume
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Bridge

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes Set MvPolynomial Flat.Volume Volumes

variable {n r : ℕ}

theorem den_nonzero (D : Data n r) : Nil.den D ≠ 0 :=
  (map_ne_zero_iff (extend n) (MvPolynomial.map_injective _ Complex.ofRealHom.injective)).mpr D.nonzero

theorem principal (D : Data n r) (h : D.ZeroCurvature) :
    (ordinary D h).OnPrincipal (Nil.den D) (Nil.num D) :=
  ⟨Set.Subset.rfl,fun _ _ _ _ _ => rfl⟩

def ArithmeticClaims : Prop :=
  ∀ N m d l, 0 < d → m ≤ N → d ≤ N → l ≤ N →
    ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l) (c : GKZ.Certificate D s L),
      Height.Bounded N _ D.den ∧ (∀ j i k, Height.Bounded N _ (D.num j i k)) ∧
      (∀ i, Height.Bounded N _ (L i)) ∧ Nil.den D ≠ 0 ∧
      (ordinary D c.laws.flat).OnPrincipal (Nil.den D) (Nil.num D) ∧
      Nonempty (Nil.UniformModel (Nil.den D) (Nil.num D)) ∧
      (∃ T : Alteration.Projective.Atlas (Nil.den D), T.Small (Height.price N)) ∧
      (∀ x ∈ Flat.Volume.interior D, Germ D (Flat.cut s moments) L (weight m d l) x) ∧
      AnalyticOnNhd ℝ (weight m d l) (Flat.Volume.interior D)

theorem arithmetic_volume : ArithmeticClaims := by
  intro N m d l hd hm hd' hl
  obtain ⟨_,_,_,D,s,L,c,hP,hC,hL⟩ := GKZ.bounded_volume N m d l hd hm hd' hl
  have hc := c.integral.data
  have h := den_nonzero D
  have he : (Nil.den D).totalDegree ≤ Height.price N := by
    rw [Nil.den,extend_degree]
    exact hP.1
  have hg (x) (hx : x ∈ Flat.Volume.interior D) :=
    germ hc.solution hc.opens hc.flat (L := L) (w := weight m d l) hc.identity hx
  exact ⟨D,s,L,c,hP,hC,hL,h,principal D c.laws.flat,Nil.uniform_of_gkz c.laws,
    Alteration.Projective.effective_atlas h he,hg,fun x hx => (hg x hx).analytic⟩

end SharpPeriods.Bridge
