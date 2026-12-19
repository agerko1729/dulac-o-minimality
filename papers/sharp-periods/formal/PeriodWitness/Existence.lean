module

public import PeriodWitness.Gauges
public import PeriodWitness.Radius
public import PeriodWitness.Valid
public import PeriodWitness.Dominance
public import PeriodWitness.Estimates
public import PeriodWitness.Lifts

@[expose] public section

/-!
# Existence of a locally controlled window as an integer sign formula
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal

namespace SourceTerms

variable {n a j l r k b s : ℕ} {W : RealSpace k → Source n a j}
  {P : CPoly j} {C : Ordinary.Numerators j r} {y : RealSpace k → Space (n+a)} {T : RealSpace k → ℝ}
  (h : SourceTerms b s W) (hy : Coordinates b y) (ht : RealTerm b 0 T)
  (hp : Integral s P) (hc : ∀ i t q, Integral s (C i t q))

include h hy ht hp hc

theorem accepts {G : RealSpace k → Gauge n a r l} {V : RealSpace k → Neighborhood n a}
    (hg : GaugeTerms b s G) (hv : BallTerms b V) (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    Says b 29 (fun x => (W x).accepts (G x) (V x) e i P C (T x) (y x)) := by
  apply Says.conj (h.valid hg hp hc hv)
  apply Says.conj ((h.dominant hv).up (by decide))
  apply Says.conj ((h.selects hv e i).up (by decide))
  exact ((h.estimates hg hv ht e).up (by decide)).conj ((h.coversAt hv e hy ht).up (by decide))

theorem window_exists (hr : r ≤ s) (hl : l ≤ s) (e : Equiv.Perm (Fin n)) (i : Fin (n+1)) :
    Says b 33 (fun x => ∃ G : Gauge n a r l, ∃ V : Neighborhood n a,
      G.degree s ∧ (W x).accepts G V e i P C (T x) (y x)) := by
  have he : Says b 33 (fun x => ∃ G : Gauge n a r l,
      G.degree s ∧ ∃ V : Neighborhood n a, (W x).accepts G V e i P C (T x) (y x)) := by
    apply exists_gauge h.room h.dim hr hl
    intro m u G hg
    apply exists_ball h.room h.dim
    intro p v V hv
    exact (h.reindex (v ∘ u)).accepts (hy.reindex (v ∘ u)) (ht.reindex (v ∘ u)) hp hc (hg.reindex v) hv e i
  refine he.iff fun x => ?_
  constructor
  · rintro ⟨G,hG,V,hV⟩
    exact ⟨G,V,hG,hV⟩
  · rintro ⟨G,V,hG,hV⟩
    exact ⟨G,hG,V,hV⟩

theorem lift (hr : r ≤ s) : Says b 33 (fun x => (W x).lift s P C (T x) (y x)) := by
  unfold Source.lift
  apply Says.conj ((h.rawGood hy).up (by decide))
  apply Says.conj ((hy.bounded ht h.room.eight).up (by decide))
  exact Says.some fun l => Says.some fun e => Says.some fun i =>
    h.window_exists hy ht hp hc hr (Nat.lt_succ_iff.mp l.isLt) e i

end SourceTerms

end SharpPeriods.Witness
