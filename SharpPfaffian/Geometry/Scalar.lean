module

public import SharpPfaffian.Geometry.Generators

@[expose] public section

/-!
# Partial scalar systems

The domains of the coefficients may be arbitrary sets. Only
their graphs carry costs. No continuous extension of a
coefficient away from its domain is assumed.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Set

set_option autoImplicit false

noncomputable section

variable {p : ℕ} {A : Assignment}

/-- A cost for a dense open smooth locus of a total scalar
function. No continuity is required at the remaining points. -/
def DenseSmooth (A : Assignment) (v r : ℕ → ℕ) : Prop :=
  ∀ m F D (f : RealSpace m → ℝ), m+1 ≤ F → Cost A (m+1) (sectionGraph univ f) F D →
    ∃ W : Set (RealSpace m), IsOpen W ∧ Dense W ∧ Cost A m W (v F) ((D+2)^r F) ∧
      ∀ x ∈ W, ContDiffAt ℝ 1 f x

/-- This system only charges the scalar solution and its base
data. In particular the graph need not be definable over A. -/
structure Scalar (A : Assignment) (G : Set (RealSpace p)) (f : RealSpace p → ℝ)
    (T : Fin p → Set (RealSpace (p+1))) (q : Fin p → RealSpace (p+1) → ℝ)
    (F D : ℕ) : Prop where
  arity : p+1 ≤ F
  positive : 0 < D
  open_set : IsOpen G
  solution : ∀ x ∈ G, ContDiffAt ℝ 1 f x
  domain : Cost A p G F D
  coefficient : ∀ k, Cost A (p+1+1) (sectionGraph (T k) (q k)) F D
  defined : ∀ k, sectionGraph G f ⊆ T k
  equation : ∀ x ∈ G, ∀ w, fderiv ℝ f x w = ∑ k, q k (Fin.snoc x (f x)) * w k

inductive ScalarGraphs (A : Assignment) : Assignment where
  | graph {p F D : ℕ} {G : Set (RealSpace p)} {f : RealSpace p → ℝ}
      {T : Fin p → Set (RealSpace (p+1))} {q : Fin p → RealSpace (p+1) → ℝ} :
      Scalar A G f T q F D → ScalarGraphs A (p+1) (sectionGraph G f) F D

theorem Scalar.continuous {G : Set (RealSpace p)} {f : RealSpace p → ℝ}
    {T : Fin p → Set (RealSpace (p+1))} {q : Fin p → RealSpace (p+1) → ℝ}
    {F D : ℕ} (h : Scalar A G f T q F D) : ContinuousOn f G :=
  fun x hx => (h.solution x hx).continuousAt.continuousWithinAt

end
end SharpLN.Triangular
