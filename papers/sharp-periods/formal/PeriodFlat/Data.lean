module

public import PeriodFlat.Matrix
public import PeriodTransport.Polynomial

@[expose] public section

/-!
# A rational system and its polynomial curvature

All equations are cleared of denominators. A solution is
required to be differentiable in real directions. Flatness
is a polynomial identity, independent of the domain of any
particular solution.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


def dv (j : Fin n) (v : Point n → ι → ℝ) (x : Point n) (i : ι) :=
  Transport.dir j (fun z => v z i) x

structure Data (n : ℕ) (ι : Type) where
  den : Poly n
  nonzero : den ≠ 0
  num : Fin n → Mat n ι

namespace Data

variable (D : Data n ι)

def size (k : ℕ) : Prop := D.den.totalDegree ≤ k ∧ ∀ j, Small (D.num j) k

def regular : Set (Point n) := {x | eval x D.den ≠ 0}

def cov (i : Fin n) (B : Mat n ι) :=
  D.den • pd i B - pderiv i D.den • B + B * D.num i

def curl (i j : Fin n) := D.cov i (D.num j) - D.cov j (D.num i)

def ZeroCurvature : Prop := ∀ i j, D.curl i j = 0

/-- Polynomial defect of the rational morphism B/den from
this connection to D₀. -/
def gap (D₀ : Data n ι) (B : Mat n ι) (j : Fin n) :=
  D₀.den • D.cov j B - D.den • (D₀.num j * B)

structure Solution (U : Set (Point n)) (v : Point n → ι → ℝ) : Prop where
  valid : U ⊆ D.regular
  diff : ∀ x ∈ U, ∀ k, DifferentiableAt ℝ (fun z => v z k) x
  ode : ∀ x ∈ U, ∀ j, eval x D.den • dv j v x = (evalM x (D.num j)).mulVec (v x)

variable {D}

theorem Solution.restrict {U W : Set (Point n)} {v : Point n → ι → ℝ}
    (h : D.Solution U v) (hw : W ⊆ U) : D.Solution W v :=
  ⟨hw.trans h.valid, fun x hx => h.diff x (hw hx), fun x hx => h.ode x (hw hx)⟩

variable {a b : ℕ}

omit [DecidableEq ι]

theorem cov_degree (h : D.size a) {B : Mat n ι} (hb : Small B b) (j : Fin n) :
    Small (D.cov j B) (a+b) := by
  have hj := (pderiv_degree j D.den).trans h.1
  exact (((hb.deriv j).scale h.1).sub (hb.scale hj)).add
    ((hb.mul (h.2 j)).mono (by omega))

theorem curl_degree (h : D.size a) (i j : Fin n) : Small (D.curl i j) (2*a) := by
  rw [two_mul]
  exact (cov_degree h (h.2 j) i).sub (cov_degree h (h.2 i) j)

theorem gap_degree (h : D.size a) {D₀ : Data n ι} (h₀ : D₀.size a)
    {B : Mat n ι} (hb : Small B a) (j : Fin n) : Small (D.gap D₀ B j) (3*a) := by
  rw [show 3*a = a+(a+a) by omega]
  exact ((cov_degree h hb j).scale h₀.1).sub (((h₀.2 j).mul hb).scale h.1)

end Data

end SharpPeriods.Flat
