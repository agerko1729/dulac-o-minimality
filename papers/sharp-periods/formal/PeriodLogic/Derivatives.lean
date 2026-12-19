module

public import PeriodLogic.Field

@[expose] public section

/-!
# Complex derivatives as bounded arithmetic expressions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset MvPolynomial SharpPeriods.AlgebraicChart

variable {n m s b : ℕ} {z : RealSpace n → Space m}
  {E : RealSpace n → Fin m → CPoly m}

variable (h : Room b s) (hm : m ≤ s) (hz : ∀ i, Term b 0 (fun x => z x i))
  (hE : ∀ i, PolyTerm b s 0 (fun x => E x i))
include h hm hz

theorem PolyTerm.partialValue {p : RealSpace n → CPoly m} (hp : PolyTerm b s 0 p) (i : Fin m) :
    Term b 8 (fun x => MvPolynomial.eval (z x) (pderiv i (p x))) :=
  (hp.diff h i).eval (fun j => (hz j).up (by omega)) h hm

include hE

theorem jacobianEntry (i j : Fin m) : Term b 8 (fun x => matrix (E x) (z x) i j) :=
  PolyTerm.partialValue h hm hz (hE i) j

theorem determinant : Term b 12 (fun x => (matrix (E x) (z x)).det) :=
  Term.det h hm (jacobianEntry h hm hz hE)

theorem speed (i j : Fin m) : Term b 14 (fun x => velocity (E x) i (z x) j) :=
  (((hE i).eval hz h hm).up (by omega)).mul (Term.inverse h hm (jacobianEntry h hm hz hE) j i) h.eight

theorem applied {p : RealSpace n → CPoly m} (hp : PolyTerm b s 0 p) (i : Fin m) :
    Term b 17 (fun x => along (p x) (z x) (velocity (E x) i (z x))) :=
  Term.sum h.eight (h.fin' hm) fun k =>
    ((PolyTerm.partialValue h hm hz hp k).up (by omega)).mul (speed h hm hz hE i k) h.eight

theorem action {f : RealSpace n → Fraction m} (hf : FracTerm b s 0 f) (i : Fin m) :
    Term b 20 (fun x => logarithmic (E x) i (f x) (z x)) := by
  have hp := applied h hm hz hE hf.num i
  have hq := applied h hm hz hE hf.den i
  have hu := ((hf.value hz h hm).up (show 0+8 ≤ 17 by omega)).mul hq h.eight
  exact ((hp.up (by omega)).sub hu h.eight).div ((hf.den.eval hz h hm).up (by omega)) h.eight

end SharpPeriods.Logic
