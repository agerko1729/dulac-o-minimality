module

public import PeriodLogic.Evaluation
public import PeriodGeometry.Rational

@[expose] public section

/-!
# Rational functions and tests of equality on finite tuples
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Logic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Height SharpPeriods.Boxes Finset SharpPeriods.AlgebraicChart MvPolynomial

variable {n m k s b d e : ℕ}

theorem Term.isZero {f : RealSpace n → ℂ} (hf : Term b d f) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => f x = 0) := hf.eq (Term.zero hb) hb

theorem Term.neZero {f : RealSpace n → ℂ} (hf : Term b d f) (hb : 2 ≤ b) :
    Says b (d+1) (fun x => f x ≠ 0) := (hf.isZero hb).neg

theorem Says.funEq {ι : Type*} [Finite ι] {α : ι → Type*} {f g : RealSpace n → (i : ι) → α i}
    (he : ∀ i, Says b d (fun x => f x i = g x i)) : Says b d (fun x => f x = g x) :=
  (Says.every he).iff fun _ => funext_iff.symm

structure FracTerm (b s d : ℕ) (p : RealSpace n → Fraction m) : Prop where
  num : PolyTerm b s d (fun x => (p x).num)
  den : PolyTerm b s d (fun x => (p x).den)

namespace FracTerm

variable {p : RealSpace n → Fraction m} {z : RealSpace n → Space m}

theorem up (hp : FracTerm b s d p) (hd : d ≤ e) : FracTerm b s e p :=
  ⟨hp.num.up hd,hp.den.up hd⟩

theorem reindex (hp : FracTerm b s d p) (r : Fin n → Fin k) :
    FracTerm b s d (fun x => p (x ∘ r)) := ⟨hp.num.reindex r,hp.den.reindex r⟩

theorem regular (hp : FracTerm b s d p) (hz : ∀ i, Term b d (fun x => z x i))
    (h : Room b s) (hm : m ≤ s) : Says b (d+8) (fun x => (p x).regular (z x)) :=
  (hp.den.eval hz h hm).neZero h.two

theorem value (hp : FracTerm b s d p) (hz : ∀ i, Term b d (fun x => z x i))
    (h : Room b s) (hm : m ≤ s) : Term b (d+8) (fun x => (p x).value (z x)) :=
  (hp.num.eval hz h hm).div (hp.den.eval hz h hm) h.eight

end FracTerm

end SharpPeriods.Logic
