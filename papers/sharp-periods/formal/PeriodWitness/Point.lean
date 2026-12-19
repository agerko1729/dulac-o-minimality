module

public import PeriodWitness.Parameters

@[expose] public section

/-!
# Membership tests on a polynomial source
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal MvPolynomial

variable {n a j m k b s : ℕ} {W : RealSpace k → Source n a j} {V : RealSpace k → Neighborhood n a}
  {y : RealSpace k → Space (n+a)}

theorem BallTerms.domain (hv : BallTerms b V) (hy : Coordinates b y) (hb : 8 ≤ b) :
    Says b 3 (fun x => y x ∈ (V x).domain) := Says.ball hy hv.center hv.outer hb

theorem BallTerms.window (hv : BallTerms b V) (hy : Coordinates b y) (hb : 8 ≤ b) :
    Says b 3 (fun x => y x ∈ (V x).window) := Says.ball hy hv.center hv.radius hb

theorem Coordinates.bounded {x : RealSpace k → Space m} (hx : Coordinates b x)
    {t : RealSpace k → ℝ} (ht : RealTerm b 0 t) (hb : 8 ≤ b) :
    Says b 2 (fun u => ∀ i, ‖x u i‖ ≤ t u) := .every fun i => (hx i).norm_le ht hb

namespace SourceTerms

variable (h : SourceTerms b s W) (hy : Coordinates b y)
include h hy

theorem equation (i : Fin (n+a)) : Term b 7 (fun x => evaluate (W x).eqs (y x) i) :=
  (h.eqs i).eval hy h.room h.dim

theorem u (i : Fin n) : Term b 7 (fun x => (W x).u (y x) i) := h.equation hy (i.castAdd a)

theorem mapped (i : Fin j) : Term b 8 (fun x => point (W x).map (y x) i) :=
  (h.map i).value hy h.room h.dim

theorem mapsTo {z : RealSpace k → Space j} (hz : Coordinates b z) :
    Says b 9 (fun x => point (W x).map (y x) = z x) :=
  Says.funEq fun i => (h.mapped hy i).eq (hz.up 8 i) h.room.two

theorem pulled {P : CPoly j} (hp : Integral s P) :
    Term b 15 (fun x => eval (point (W x).map (y x)) P) :=
  (hp.term h.room 8).eval (h.mapped hy) h.room h.dest

theorem rawGood : Says b 8 (fun x => y x ∈ (W x).raw.good) :=
  (Says.every fun i : Fin a => (h.equation hy (i.natAdd n)).isZero h.room.two).conj
    (Says.every fun i => (h.u hy i).neZero h.room.two)

theorem part (hv : BallTerms b V) : Says b 8 (fun x => y x ∈ (W x).part (V x)) :=
  ((hv.domain hy h.room.eight).up (by decide)).conj
    (Says.every fun i : Fin a => (h.equation hy (i.natAdd n)).isZero h.room.two)

theorem good (hv : BallTerms b V) : Says b 8 (fun x => y x ∈ (W x).good (V x)) :=
  (h.part hy hv).conj (Says.every fun i => (h.u hy i).neZero h.room.two)

end SourceTerms

end SharpPeriods.Witness
