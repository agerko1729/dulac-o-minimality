module

public import PeriodWitness.Disc
public import PeriodLogic.Derivatives
public import PeriodLogic.Balls

@[expose] public section

/-!
# Variable chart coefficients and coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart Horizontal MvPolynomial

variable {n a j r l m k b s : ℕ}

def Coordinates (b : ℕ) (z : RealSpace k → Space m) : Prop :=
  ∀ i, Term b 0 (fun x => z x i)

theorem Coordinates.reindex {z : RealSpace k → Space m} (h : Coordinates b z) (u : Fin k → Fin n) :
    Coordinates b (fun x => z (x ∘ u)) := fun i => (h i).reindex u

theorem Coordinates.of_name {z : RealSpace k → Space m} (h : ∀ i, Name (fun x => z x i)) (hb : 2 ≤ b) :
    Coordinates b z := fun i => (h i).term hb

theorem Coordinates.up {z : RealSpace k → Space m} (h : Coordinates b z) (d : ℕ) (i : Fin m) :
    Term b d (fun x => z x i) := (h i).up (Nat.zero_le _)

structure SourceTerms (b s : ℕ) (W : RealSpace k → Source n a j) : Prop where
  room : Room b s
  dim : n+a ≤ s
  dest : j ≤ s
  eqs : ∀ i, PolyTerm b s 0 (fun x => (W x).eqs i)
  map : ∀ i, FracTerm b s 0 (fun x => (W x).map i)

structure GaugeTerms (b s : ℕ) (G : RealSpace k → Gauge n a r l) : Prop where
  rank : r ≤ s
  width : l ≤ s
  rows : ∀ i t, FracTerm b s 0 (fun x => (G x).rows i t)
  left : ∀ i t q, FracTerm b s 0 (fun x => (G x).left i t q)
  recover : ∀ t q, Term b 0 (fun x => (G x).recover t q)

structure BallTerms (b : ℕ) (V : RealSpace k → Neighborhood n a) : Prop where
  center : Coordinates b (fun x => (V x).center)
  outer : RealTerm b 0 (fun x => (V x).outer)
  radius : RealTerm b 0 (fun x => (V x).radius)
  scale : RealTerm b 0 (fun x => (V x).scale)

variable {W : RealSpace k → Source n a j} {G : RealSpace k → Gauge n a r l}
  {V : RealSpace k → Neighborhood n a}

theorem SourceTerms.reindex (h : SourceTerms b s W) (u : Fin k → Fin m) :
    SourceTerms b s (fun x => W (x ∘ u)) :=
  ⟨h.room,h.dim,h.dest,fun i => (h.eqs i).reindex u,fun i => (h.map i).reindex u⟩

theorem GaugeTerms.reindex (h : GaugeTerms b s G) (u : Fin k → Fin m) :
    GaugeTerms b s (fun x => G (x ∘ u)) :=
  ⟨h.rank,h.width,fun i t => (h.rows i t).reindex u,fun i t q => (h.left i t q).reindex u,
    fun t q => (h.recover t q).reindex u⟩

theorem BallTerms.reindex (h : BallTerms b V) (u : Fin k → Fin m) :
    BallTerms b (fun x => V (x ∘ u)) :=
  ⟨h.center.reindex u,h.outer.reindex u,h.radius.reindex u,h.scale.reindex u⟩

/-- Only the fixed system needs integer coefficients. -/
def Integral (s : ℕ) (p : CPoly j) : Prop :=
  p.totalDegree ≤ s ∧ ∀ e, ∃ z : ℤ, p.coeff e = (z : ℂ) ∧ z.natAbs ≤ s

theorem Integral.mono {p : CPoly j} (h : Integral s p) (hs : s ≤ b) : Integral b p :=
  ⟨h.1.trans hs,fun e => let ⟨z,hz,he⟩ := h.2 e; ⟨z,hz,he.trans hs⟩⟩

theorem Integral.term {p : CPoly j} (hp : Integral s p) (h : Room b s) (d : ℕ) :
    PolyTerm b s d (fun _ : RealSpace k => p) := PolyTerm.integral p h hp.1 hp.2

end SharpPeriods.Witness
