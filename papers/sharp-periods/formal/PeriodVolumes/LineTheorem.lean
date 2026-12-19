module

public import PeriodVolumes.Line
public import PeriodDomains.Consequences

@[expose] public section

/-!
# Sharp bounds for polynomial integrals on the real line

The number of components is part of the format. A smaller
geometric component bound can be used in place of the
automatic one. The polynomial degree and the semialgebraic
input budget enter the degree of the sharp filtration.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Volumes

open SharpLN.LN Set MeasureTheory Boxes SharpLN SharpLN.Filtration
open SharpLN.Delineation (ListBound)

namespace Line

variable {k N M H d : ℕ}

def automatic (N H : ℕ) := (2*Delineation.price N H+2)^4

theorem automatic_primrec : Primrec₂ automatic := by
  have hp : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp₂ (Primrec.nat_add.comp₂ (Primrec.nat_mul.comp₂ (.const _) Delineation.price_primrec)
    (.const _)) (.const _)

structure Input (k N M H d : ℕ) where
  formula : SignFormula N (k+1)
  arity : k+1 ≤ N
  bound : ListBound formula.tests H
  poly : RPoly (k+1)
  degree : poly.totalDegree ≤ d
  count : ∀ t, ENat.card (ConnectedComponents (fiber formula.realize t)) ≤ M

def input (q : SignFormula N (k+1)) (hk : k+1 ≤ N) (hq : ListBound q.tests H)
    (p : RPoly (k+1)) (hd : p.totalDegree ≤ d) : Input k N (automatic N H) H d :=
  ⟨q,hk,hq,p,hd,fiber_components (Signs.of_formula q hk hq)⟩

def baseFormat (k M : ℕ) := format k M (k+2)

def charge (H d : ℕ) := max 1 (max H d)

variable (S : Input k N M H d)

def Input.domain := Line.domain S.formula.realize S.poly

def Input.value := integral S.formula.realize S.poly

def Input.graph := Volumes.graph S.domain S.value

theorem Input.analytic :
    Psi (k+1) S.graph (baseFormat k M) (Line.degree M ((H+2)^cadExponent N) d) ∧
    Psi k S.domain (baseFormat k M) (Line.degree M ((H+2)^cadExponent N) d) :=
  polynomial_cost S.formula.realize S.poly (quantified_cost S.formula S.arity S.bound).1 S.degree S.count

private theorem budget (k N M H d : ℕ) :
    degree M ((H+2)^cadExponent N) d ≤
      (baseFormat k M+3) * (charge H d+baseFormat k M+2)^cadExponent N := by
  let A := baseFormat k M
  let w := charge H d+A+2
  let e := cadExponent N
  have hA : 2*M+5 ≤ A := by unfold A baseFormat format; omega
  have hD : d ≤ charge H d := le_max_of_le_right (le_max_right _ _)
  have hH : H ≤ charge H d := le_max_of_le_right (le_max_left _ _)
  have hw : 0 < w := by omega
  have he : 3 ≤ e := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 1000) (show 1 ≤ N+2 by omega)
    unfold e cadExponent
    omega
  have h₁ : (H+2)^e ≤ w^e := Nat.pow_le_pow_left (by omega) _
  have h₂ : 4+15*M+M*(M*12) ≤ w^e := calc
    _ ≤ (2*M+5)^3 := by ring_nf; omega
    _ ≤ w^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right hw he
  have h₃ : d+1 ≤ w^e := (show d+1 ≤ w by omega).trans
    (by simpa using Nat.pow_le_pow_right hw (show 1 ≤ e by omega))
  change degree M ((H+2)^e) d ≤ (A+3)*w^e
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show 5 ≤ A+3 by omega))
  unfold degree endpointDegree
  omega

inductive Integrals : Assignment
  | graph {k N M H d : ℕ} (S : Input k N M H d) :
      Integrals (k+1) S.graph (max (baseFormat k M) N) (charge H d)

theorem presentations {n F D : ℕ} {X : Set (RealSpace n)} (h : Integrals n X F D) :
    1 ≤ D ∧ ∃ A ≤ F, ∃ r ≤ F, Psi n X A ((A+3) * (D+A+2)^cadExponent r) := by
  cases h with
  | graph S =>
    exact ⟨le_max_left _ _,_,le_max_left _ _,_,le_max_right _ _,
      S.analytic.1.enlarge le_rfl (budget ..)⟩

def Input.zeroSet (q : RPoly (k+1)) :=
  {t | t ∈ S.domain ∧ MvPolynomial.eval (Fin.snoc t (S.value t)) q = 0}

theorem Input.zeroSet_eq (q : RPoly (k+1)) :
    S.zeroSet q = Formula.existsLast (S.graph ∩ zeros q) := by
  ext t
  simp [Input.zeroSet,Formula.existsLast,Input.graph,zeros,and_assoc]

/-- A single sharp filtration and component bound in every
parameter dimension. The integrand may have arbitrarily high
degree without affecting the format. -/
def Claims : Prop :=
  Primrec₂ automatic ∧ Effective Integrals ∧
  ∃ B G, Reduct.Sharp Integrals B G ∧
    ∀ k N M H d (S : Input k N M H d),
      Psi (k+1) S.graph (baseFormat k M) (degree M ((H+2)^cadExponent N) d) ∧
      B (k+1) S.graph (max (baseFormat k M) N) (charge H d) ∧
      B k S.domain (max (baseFormat k M) N) (charge H d) ∧
      ∀ q, b₀ (S.zeroSet q) ≤ (↑((charge H d+q.totalDegree+2)^G (max (baseFormat k M) N)) : ℕ∞)

theorem polynomial_integrals_verified : Claims := by
  have he := effective_of_presentations (L := Integrals) (fun _ _ _ _ h => presentations h)
  obtain ⟨B,G,hG⟩ := sharp_of_presentations (L := Integrals) (fun _ _ _ _ h => presentations h)
  refine ⟨automatic_primrec,he,B,G,hG,fun k N M H d S => ?_⟩
  have hh := Cost.atom (Integrals.graph S)
  refine ⟨S.analytic.1,hG.keep _ _ _ _ hh,?_,fun q => ?_⟩
  · have hx : Formula.existsLast S.graph = S.domain := by ext; simp [Formula.existsLast,Input.graph]
    rw [← hx]
    exact hG.keep _ _ _ _ (Formula.existsLast_cost hh)
  · rw [S.zeroSet_eq]
    apply hG.components
    apply hG.keep
    apply Formula.existsLast_cost
    exact (hh.inter (Cost.poly q)).enlarge (by have := S.arity; omega) le_rfl

end Line


end SharpPeriods.Volumes
