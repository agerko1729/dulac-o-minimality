module

public import SharpPfaffian.Chain.Data
public import SharpPfaffian.Extension.LNBase
public import SharpPfaffian.Extension.Language

@[expose] public section

/-!
# The analytic generators of the LN-Pfaffian structure

A coefficient is defined on a base-definable partial domain
containing every attained prefix. An output function is subject
to the analogous condition on the joint state. There are no
definability requirements on the attained images themselves.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {p n : ℕ}

def initial (i : Fin n) (z : RealSpace n) : RealSpace (i.val+1) :=
  fun j => z (Fin.castLE i.isLt j)

/-- A witness in the reading of equations (146)–(148) in the paper.
No conditions are imposed on the total representatives off the
indicated domains. -/
structure Witness (p n : ℕ) where
  G : Set (RealSpace p)
  open_set : IsOpen G
  f : RealSpace p → RealSpace n
  analytic : ∀ x ∈ G, AnalyticAt ℝ f x
  coefficientDomain : (i : Fin n) → Fin p → Set (RealSpace (i.val+1))
  b : (i : Fin n) → Fin p → RealSpace (i.val+1) → ℝ
  attained : ∀ i j x, x ∈ G → initial i (f x) ∈ coefficientDomain i j
  equation : ∀ i j x, x ∈ G →
    fderiv ℝ (fun z => f z i) x (Pi.single j 1) = b i j (initial i (f x))
  outputDomain : Set (RealSpace n)
  output : RealSpace n → ℝ
  range_in : ∀ x ∈ G, f x ∈ outputDomain
  analytic_output : ∀ x ∈ G, AnalyticAt ℝ (output ∘ f) x

def LNDefinable (X : Set (RealSpace p)) : Prop :=
  (univ : Set ℝ).Definable (SharpPeriods.Language.language LNGraphs) X

namespace Witness

variable (g : Witness p n)

def graph := sectionGraph g.G (g.output ∘ g.f)

def supported : Prop :=
  LNDefinable g.G ∧
    (∀ i j, LNDefinable (sectionGraph (g.coefficientDomain i j) (g.b i j))) ∧
    LNDefinable (sectionGraph g.outputDomain g.output)

def chain : Extension.Chain.Data p n where
  domain := g.G
  open_set := g.open_set
  f := g.f
  solution := fun x hx => (g.analytic x hx).contDiffAt
  rule := fun i j => .states i (g.coefficientDomain i j) (g.b i j)
  defined := g.attained
  equation := by
    intro i x hx u
    conv_lhs => rw [← Finset.univ_sum_single u, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change _ = g.b i j (initial i (g.f x)) * u j
    rw [← g.equation i j x hx, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul,
      smul_eq_mul, mul_one]

/-- Count the base data at their own sharp costs. -/
def charged (A : Assignment) (F D : ℕ) :=
  p+1 ≤ F ∧ g.chain.Charged A F D ∧
    Cost A (n+1) (sectionGraph g.outputDomain g.output) F D

def slots (p n : ℕ) : Fin (n+1) → Fin (p+1) ⊕ Fin n :=
  Fin.snoc Sum.inr (.inl (Fin.last p))

theorem graph_eq :
    g.graph = g.chain.test (slots p n) (sectionGraph g.outputDomain g.output) := by
  have he (z : RealSpace (p+1)) (v : RealSpace n) :
      Extension.Chain.read (slots p n) z v = Fin.snoc v (z (Fin.last p)) := by
    refine funext (Fin.lastCases ?_ (fun i => ?_)) <;>
      simp [Extension.Chain.read, slots]
  ext z
  change (Fin.init z ∈ g.G ∧ z (Fin.last p) = g.output (g.f (Fin.init z))) ↔
    (Fin.init z ∈ g.G ∧ Extension.Chain.read (slots p n) z (g.f (Fin.init z)) ∈
      sectionGraph g.outputDomain g.output)
  rw [he]
  simp only [sectionGraph, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
  exact and_congr_right fun hx => ⟨fun h => ⟨g.range_in _ hx, h⟩, fun h => h.2⟩

theorem charged_graph {A : Assignment} {F D : ℕ} (h : g.charged A F D) :
    Extension.Chain.Graphs A (p+1) g.graph F D := by
  rw [g.graph_eq]
  exact .test _ _ _ h.2.1 h.1 h.2.2

end Witness

end SharpLN.Pfaffian
