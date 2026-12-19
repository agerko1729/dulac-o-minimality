module

public import PeriodHeight.Matrix
public import PeriodFlat.Theorem

@[expose] public section

/-!
# Coefficient growth of curvature and recovery relations

One common scale bounds the initial and current data, the
number of states, the degrees and the coefficient sums.
A nonzero relation has coefficient sum at most six times
the fourth power of that scale.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Height

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat

variable {n t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {D₀ : Data n ι}

structure Scale (E : Stage D₀) (t : ℕ) : Prop where
  large : 16 ≤ t
  rank : Fintype.card ι ≤ t
  degree : E.bounded t
  first : Arithmetic D₀ t
  current : Arithmetic E.system t
  back : Tall E.back t

namespace Scale

variable {E : Stage D₀} (h : Scale E t)

include h

theorem mono {k : ℕ} (he : t ≤ k) : Scale E k :=
  ⟨h.large.trans he, h.rank.trans he, Stage.enlarge h.degree he, h.first.mono he,
    h.current.mono he, h.back.mono he⟩

theorem cov (k : Fin n) {B : Mat n ι} (hb : Tall B t) (hd : Small B t) :
    Tall (E.system.cov k B) (3*t^3) := by
  have h₁ := (hb.deriv hd k).scale h.current.1
  have h₂ := hb.scale (h.current.1.derivative h.degree.2.1.1 k)
  have h₃ := hb.mul (h.current.2 k) h.rank
  exact ((h₁.sub h₂).add h₃).mono (by ring_nf; rfl)

theorem curl (i j : Fin n) : Tall (E.system.curl i j) (6*t^3) := by
  have hu (a b : Fin n) := h.cov a (h.current.2 b) (h.degree.2.1.2 b)
  exact ((hu i j).sub (hu j i)).mono (by omega)

theorem gap (i : Fin n) : Tall (E.system.gap D₀ E.back i) (4*t^4) := by
  have h₁ := (h.cov i h.back h.degree.2.2).scale h.first.1
  have h₂ := (Tall.mul (h.first.2 i) h.back h.rank).scale h.current.1
  exact (h₁.sub h₂).mono (by ring_nf; rfl)

theorem constraint {M : Mat n ι} (hM : E.constraint M) : Tall M (6*t^4) := by
  rcases hM with ⟨i,j,rfl⟩ | ⟨j,rfl⟩
  · have hl := h.large
    exact (h.curl i j).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (h.gap j).mono (by omega)

end Scale

end SharpPeriods.Height
