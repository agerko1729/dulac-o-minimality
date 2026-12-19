module

public import SharpLN.FiberCriterion
public import SharpLN.SmoothBuildFibers
public import SharpLN.LayerCosts
public import SharpLN.RecursiveGraphs
public import SharpLN.SharpComparison
public import SharpLN.TupleMultiplicity
public import SharpLN.TupleGraphBounds

/-!
# Effective sharp o-minimality of the LN exponential structure

The fiber estimate uses signed counts on regular arrangements.
The exponent in the annular estimate is chosen before the product,
so it does not depend on any of the inner radii. The final filtration
charges real LN graphs by the original presentation format. It
also includes the graph of unrestricted real exponentiation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN

open FiberDescent Filtration

/-- Lemma 2.1. All target values are allowed, in every dimension. -/
theorem factored_fiber_bound : FactoredFiberBound :=
  SmoothSA.Flags.build.fibers SmoothSA.Flags.layerPower_primrec

/-- The regular-zero estimate on ordinary polydiscs. -/
theorem ordinary_bound : ∃ E, Primrec E ∧ Annular.OrdinaryEstimate E :=
  ordinary_of_fibers factored_fiber_bound

/-- A single exponent for every product of normalized discs,
annuli and punctured discs. -/
theorem annular_bound : ∃ E, Primrec E ∧ Annular.ProductEstimate E :=
  annular_of_fibers factored_fiber_bound

/-- The regular-zero conclusion of Theorem 4.1 as a bound on
an actual set. There is no modulus parameter in the exponent. -/
theorem annular_regular_zeros :
    ∃ E : ℕ → ℕ, Primrec E ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (P : Annular.Product J)
        (l : ℝ) (k B d : ℕ) (G : Annular.Chain P l k B) (T : Annular.Tests J k d),
        {z | G.IsRegularZero T z}.Finite ∧
        {z | G.IsRegularZero T z}.ncard ≤ (d+2)^E B := by
  obtain ⟨E,hE,h⟩ := ordinary_bound
  exact Annular.regular_zeros_of_curve hE h Annular.curveReduction

/-- Theorem 4.1, counting isolated zeros with their local
holomorphic multiplicities, defined by nearby regular fibers. -/
theorem annular_multiplicities : ∃ E, Primrec E ∧ Annular.MultiplicityEstimate E :=
  multiplicities_of_fibers factored_fiber_bound

/-- Intrinsic zeros on a complex LN cell with variable radii.
Point coordinates contribute no equations. -/
theorem cell_multiplicities : ∃ E, Primrec E ∧ LN.CellZeros.OriginalEstimate E :=
  original_cell_multiplicities_of_fibers factored_fiber_bound

/-- The intrinsic multiplicity estimate for a tuple of separately
charged chains on the same extended cell. -/
theorem tuple_multiplicities : ∃ E, Primrec E ∧ LN.CellZeros.TupleEstimate E :=
  tuple_multiplicities_of_fibers factored_fiber_bound

/-- Component estimate for independent real graph products,
including unrestricted exponential and Boolean sign tests. -/
theorem original_products : ∃ P, Primrec P ∧ Monotone P ∧ Presentation.OriginalProductEstimate P :=
  original_products_of_fibers factored_fiber_bound

/-- Theorem 1.2 for integer budgets on presentations. -/
theorem effective_ln_exp : EffectiveLNExp :=
  effective_of_fibers factored_fiber_bound

/-- Theorem 1.2 with the original LN graph costs, sharp operations,
component bounds in every arity and compatible cylindrical cells. -/
theorem effective_original_ln_exp : EffectiveOriginalLNExp :=
  effective_ln_exp.original

/-- The sharp filtration, stated field by field, in the first-order
language. This also charges arbitrary polynomial tests on chain
states and controls their formulas as in Corollary 1.3. -/
theorem sharp_ln_exp : ∃ A E U, Model.SharpFiltration A E U :=
  Model.sharp_statement (Model.original_of_fibers factored_fiber_bound)

/-- Explicit recursive integer minima in the original graph charge.
The coefficient list of the polynomial bound is primitive recursive
in format. The same filtration works for all rounding conventions. -/
theorem sharp_ln_exp_original :
    ∃ A E U, Model.SharpFiltration A E U ∧ Primrec (boundPolyCode ∘ E) ∧
      ∀ n (C : LN.Cell n) δ f, LN.LegalGraph C δ f →
        ∀ s : LN.RecursiveFormat.Convention,
          A (n+1) (LN.graph C f) (max 2 (max (LN.RecursiveFormat.charge s C δ f) (n+1))) 1 := by
  obtain ⟨A,E,U,h⟩ := sharp_ln_exp
  exact ⟨A,E,U,h,h.polynomial_code,fun _ _ _ _ hg s => h.ln _ _ _ _ _ (minimum_atMost hg s)⟩

/-- Ordinary o-minimality over arbitrary parameters in the named
first-order expansion of the real field. -/
theorem ln_exp_o_minimal {A S : Set ℝ} (h : A.Definable₁ Model.language S) :
    ∃ N, Unary.IntervalPartition S N :=
  Model.o_minimal effective_ln_exp.components h

end SharpLN
