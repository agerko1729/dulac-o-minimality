module

public import PeriodWitness.Inverse

@[expose] public section

/-!
# Finitely many coefficient and inverse tests suffice
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial

section

variable {m k b s : ℕ} {p : RealSpace k → CPoly m} {T : RealSpace k → ℝ}

theorem coeff_iff (f : CPoly m) (hf : f.totalDegree ≤ s) (R : ℝ) :
    boundedCoeffs f R ↔ ∀ e : Connection.Power m s, ‖f.coeff e‖ ≤ R := by
  constructor
  · exact fun h e => h e
  · intro h e
    by_cases he : e.degree ≤ s
    · exact h ⟨e,he⟩
    · rw [outside hf he,norm_zero]
      exact (norm_nonneg _).trans (h ⟨0,by simp⟩)

theorem coeff_bounded (hp : PolyTerm b s 0 p) (ht : RealTerm b 0 T) (hb : 8 ≤ b) :
    Says b 2 (fun x => boundedCoeffs (p x) (T x)) :=
  (Says.every fun e => (hp.coeff e).norm_le ht hb).iff fun x => (coeff_iff _ (hp.degree x) _).symm

end

namespace SourceTerms

variable {n a j k b s r l : ℕ} {W : RealSpace k → Source n a j} {V : RealSpace k → Neighborhood n a}
  {G : RealSpace k → Gauge n a r l} {y : RealSpace k → Space (n+a)}
  {T : RealSpace k → ℝ} (h : SourceTerms b s W) (hg : GaugeTerms b s G)
  (hv : BallTerms b V) (ht : RealTerm b 0 T)

include h hg hv ht

theorem estimates (e : Equiv.Perm (Fin n)) :
    Says b 17 (fun x => (W x).estimates (G x) (V x) e (T x)) := by
  unfold Source.estimates
  apply Says.conj
  · exact Says.every fun i => (coeff_bounded (h.eqs i) ht h.room.eight).up (by decide)
  apply Says.conj
  · exact Says.every fun i => Says.every fun t => Says.every fun q =>
      ((coeff_bounded (hg.left i t q).num ht h.room.eight).conj
        (coeff_bounded (hg.left i t q).den ht h.room.eight)).up (by decide)
  apply Says.conj ((hv.center.bounded ht h.room.eight).up (by decide))
  apply Says.conj ((hv.radius.le ht h.room.two).up (by decide))
  apply Says.conj ((hv.scale.le ht h.room.two).up (by decide))
  exact h.inverse hg hv ht e

end SourceTerms

end SharpPeriods.Witness
