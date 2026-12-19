module

public import PeriodHeight.Majorant

@[expose] public section

/-!
# The integer flat system within the elementary estimate

All integer coefficient bounds here concern the system in the
universal coefficient variables. The inputs at which the volume
is evaluated may be arbitrary real numbers.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat.Volume Volumes

def Bounded (N n : ℕ) (p : Poly n) : Prop :=
  p.totalDegree ≤ price N ∧ ∀ e, ∃ z : ℤ, p.coeff e = (z : ℝ) ∧ z.natAbs ≤ price N

def BoundedClaims : Prop :=
  ∀ N m d l, 0 < d → m ≤ N → d ≤ N → l ≤ N →
    price N ≤ periodFormat N ∧ arity m d l ≤ price N ∧ rank m d l ≤ price N ∧
    ∃ (D : Sys m d l) (s : Finset (J m d l)) (L : Values m d l),
      IntegralData D s L ∧ Bounded N _ D.den ∧ (∀ j i k, Bounded N _ (D.num j i k)) ∧
        ∀ i, Bounded N _ (L i)

theorem bounded_volume : BoundedClaims := by
  intro N m d l hd hm hd' hl
  obtain ⟨D,s,L,h⟩ := integer_volume m d l hd
  obtain ⟨ha,hr,hg,hc⟩ := majorant hm hd' hl
  have he : degree m d l ≤ price N := (Nat.le_add_left _ _).trans hg
  have ha' := h.constants.mono hc
  exact ⟨price_le _, ha, hr, D, s, L, h, ⟨h.numerators.1.trans he, ha'.1.coefficient⟩,
    fun j i k => ⟨(h.numerators.2 j i k).trans he, (ha'.2 j i k).coefficient⟩,
    fun i => ⟨(h.row i).1.trans hg, ((h.row i).2.mono hc).coefficient⟩⟩

end SharpPeriods.Height
