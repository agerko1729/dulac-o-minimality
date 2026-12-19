module

public import PeriodWitness.Compatibility

@[expose] public section

/-!
# Algebraic validity on the full ball domain
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal MvPolynomial

namespace SourceTerms

variable {n a j r l k b s : ℕ} {W : RealSpace k → Source n a j} {G : RealSpace k → Gauge n a r l}
  {P : CPoly j} {C : Ordinary.Numerators j r} {y : RealSpace k → Space (n+a)}
  (h : SourceTerms b s W) (hy : Coordinates b y) (hg : GaugeTerms b s G)
  (hp : Integral s P) (hc : ∀ i t q, Integral s (C i t q))
  {V : RealSpace k → Neighborhood n a} (hv : BallTerms b V)

include h hg hp hc hy

theorem at_good : Says b 28 (fun x =>
    (∀ i, ((W x).map i).regular (y x)) ∧ eval (point (W x).map (y x)) P ≠ 0 ∧
    (∀ t q, ((G x).rows t q).regular (y x)) ∧ (G x).recover * values (G x).rows (y x) = 1 ∧
    (W x).compatible (G x) P C (y x)) := by
  apply Says.conj
  · exact Says.every fun i => ((h.map i).regular hy h.room h.dim).up (by decide)
  apply Says.conj ((h.pulled hy hp).neZero h.room.two |>.up (by decide))
  apply Says.conj
  · exact Says.every fun i => Says.every fun q => ((hg.rows i q).regular hy h.room h.dim).up (by decide)
  exact ((h.identity hy hg).up (by decide)).conj (h.compatible hy hg hp hc)

omit hy
include hv

theorem valid : Says b 29 (fun x => (W x).valid (G x) (V x) P C) := by
  unfold Source.valid
  apply Says.conj
  · apply Says.allComplexes (h.room.fin h.dim)
    intro t r y hy
    have hy' := Coordinates.of_name hy h.room.two
    exact (((hv.reindex r).domain hy' h.room.eight).up (by decide)).imp
      (((determinant h.room h.dim hy' (h.reindex r).eqs).neZero h.room.two).up (by decide))
  apply Says.conj
  · apply Says.allComplexes (h.room.fin h.dim)
    intro t r y hy
    have hy' := Coordinates.of_name hy h.room.two
    apply Says.imp (((h.reindex r).part hy' (hv.reindex r)).up (by decide))
    exact Says.every fun i => Says.every fun u => Says.every fun q =>
      (((hg.reindex r).left i u q).regular hy' h.room h.dim).up (by decide)
  apply Says.allComplexes (h.room.fin h.dim)
  intro t r y hy
  have hy' := Coordinates.of_name hy h.room.two
  exact (((h.reindex r).good hy' (hv.reindex r)).up (by decide)).imp
    ((h.reindex r).at_good hy' (hg.reindex r) hp hc)

end SourceTerms

end SharpPeriods.Witness
