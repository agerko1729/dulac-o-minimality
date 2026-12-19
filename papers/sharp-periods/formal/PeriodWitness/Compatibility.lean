module

public import PeriodWitness.Point

@[expose] public section

/-!
# Chart and gauge compatibility as an integer sign formula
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

include h hy hg

theorem value (t : Fin l) (q : Fin r) : Term b 8 (fun x => values (G x).rows (y x) t q) :=
  (hg.rows t q).value hy h.room h.dim

theorem left (i : Fin n) (t q : Fin l) : Term b 8 (fun x => values ((G x).left i) (y x) t q) :=
  (hg.left i t q).value hy h.room h.dim

theorem identity : Says b 12 (fun x => (G x).recover * values (G x).rows (y x) = 1) := by
  have ht (i : Fin r) (q : Fin l) : Term b 8 (fun x => (G x).recover i q) :=
    (hg.recover i q).up (by decide)
  apply Says.funEq
  intro i
  apply Says.funEq
  intro j
  exact (Term.matrixMul h.room hg.width ht (h.value hy hg) i j).eq (Term.matrixOne h.room i j) h.room.two

include hp hc

omit hg in
theorem connection (i : Fin n) (t q : Fin r) :
    Term b 23 (fun x => (W x).connection P C i (y x) t q) := by
  unfold Source.connection
  apply Term.sum h.room.eight (h.room.fin' h.dest)
  intro u
  have he := (h.pulled hy (hc u t q)).div (h.pulled hy hp) h.room.eight
  exact (Logic.action h.room h.dim hy h.eqs (h.map u) (i.castAdd a)).mul (he.up (by decide)) h.room.eight

theorem compatible : Says b 28 (fun x => (W x).compatible (G x) P C (y x)) := by
  have hv (t q) : Term b 23 (fun x => values (G x).rows (y x) t q) :=
    (h.value hy hg t q).up (by decide)
  apply Says.every
  intro i
  apply Says.funEq
  intro t
  apply Says.funEq
  intro q
  have hl := Term.matrixMul h.room hg.rank hv (h.connection hy hp hc i) t q
  have hr := Term.matrixMul h.room hg.width (h.left hy hg i) (h.value hy hg) t q
  have hd := Logic.action h.room h.dim hy h.eqs (hg.rows t q) (i.castAdd a)
  exact ((hd.up (by decide)).add hl h.room.eight).eq (hr.up (by decide)) h.room.two

end SourceTerms

end SharpPeriods.Witness
