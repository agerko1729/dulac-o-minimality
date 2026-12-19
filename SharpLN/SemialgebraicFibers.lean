module

public import SharpLN.FiberDescent
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Semialgebraic input to Lemma 2.1

The endpoint map itself need not be semialgebraic. We count the
polynomial tests for the piece, the compact set and the graph of B.
The rank and angle hypotheses are expressed using local charts.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set Function
open scoped ContDiff

/-- Membership is determined by signs of at most `D` distinct
real polynomials of degree at most `D`. -/
def SignBudget {α σ : Type*} (coord : α → σ → ℝ) (S : Set α) (D : ℕ) : Prop :=
  ∃ polys : Finset (MvPolynomial σ ℝ), polys.card ≤ D ∧
    (∀ p ∈ polys, p.totalDegree ≤ D) ∧
    ∀ x y, (∀ p ∈ polys, (0 < MvPolynomial.eval (coord x) p ↔ 0 < MvPolynomial.eval (coord y) p) ∧
      (MvPolynomial.eval (coord x) p = 0 ↔ MvPolynomial.eval (coord y) p = 0)) → (x ∈ S ↔ y ∈ S)

def coords {m : ℕ} (x : E m) : Fin m → ℝ := fun i => x i

/-- Coordinates of a base point followed by the matrix entries. -/
noncomputable def matrixCoords {m q : ℕ} (p : E m × (E m →L[ℝ] E q)) :
    Fin m ⊕ (Fin q × Fin m) → ℝ :=
  Sum.elim (coords p.1) (fun ij => p.2 (EuclideanSpace.single ij.2 1) ij.1)

variable {m q k : ℕ}

/-- Local parametrization of the piece at one point, with injective
tangent image and the inequality (2.3). The behavior of `φ`
outside `U` does not enter the conditions. -/
structure TangentChart (S : Set (E m)) (x : S) (L : E q →L[ℝ] E k)
    (B : E m →L[ℝ] E q) (b : ℝ) where
  φ : E k → S
  center : φ 0 = x
  U : Set (E k)
  openU : IsOpen U
  zero_mem : 0 ∈ U
  embedded : Topology.IsEmbedding (fun t : U => φ t)
  image_open : IsOpen (φ '' U)
  smooth : ContDiffOn ℝ ∞ (fun t => (φ t).val) U
  tangent : E k →L[ℝ] E m
  derivative : HasStrictFDerivAt (fun t => (φ t).val) tangent 0
  rank : Injective (B.comp tangent)
  angle : ∀ u, b * ‖B (tangent u)‖ ≤ ‖L (B (tangent u))‖

/-- A factored differential as in §2.2. We use the contraction
property of the matrix with orthonormal rows. -/
structure Presentation (q : ℕ) (b η : ℝ) (D : ℕ) (p : Piece m k) where
  K : Set (E m)
  compact : IsCompact K
  included : p.source ⊆ K
  locClosed : IsLocallyClosed p.source
  H : E m → E q
  A : E m → (E q →L[ℝ] E q)
  B : E m → (E m →L[ℝ] E q)
  L : E q →L[ℝ] E k
  projection : ∀ v, ‖L v‖ ≤ ‖v‖
  map_eq : p.map = fun x => L (H x.val)
  smooth : ∀ x ∈ K, ContDiffAt ℝ ∞ H x
  derivative : ∀ x ∈ K, HasStrictFDerivAt H ((A x).comp (B x)) x
  continuous_B : ContinuousOn B K
  close_A : ∀ x ∈ K, ∀ v, ‖A x v - v‖ ≤ η * ‖v‖
  charts : ∀ x : p.source, Nonempty (TangentChart p.source x L (B x.val) b)
  piece_cost : SignBudget coords p.source D
  compact_cost : SignBudget coords K D
  rule_cost : SignBudget matrixCoords {w | w.1 ∈ K ∧ w.2 = B w.1} D

/-- This class has no counting or Stokes hypothesis. -/
def factored (m q : ℕ) : Family m := fun _ b η D p => Nonempty (Presentation q b η D p)

theorem Presentation.openMap {b η : ℝ} {D : ℕ} {p : Piece m k}
    (d : Presentation q b η D p) (hlt : η < b) : IsOpenMap p.map := by
  refine factored_isOpenMap p.map d.L d.projection b η hlt fun x => ?_
  let a := x.val
  obtain ⟨c⟩ := d.charts x
  have ha : a ∈ d.K := d.included x.prop
  have hc : ContinuousAt c.φ 0 :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr c.derivative.continuousAt
  refine ⟨c.φ, d.A a, (d.B a).comp c.tangent, c.center, hc, c.rank, c.angle,
    d.close_A a ha, ?_⟩
  have h₁ : HasStrictFDerivAt d.H ((d.A a).comp (d.B a)) (c.φ 0).val := by
    rw [c.center]
    exact d.derivative _ ha
  have h₂ := h₁.comp 0 c.derivative
  have h₃ := d.L.hasStrictFDerivAt.comp 0 h₂
  rw [d.map_eq]
  exact h₃

/-- Reduction of the manuscript's semialgebraic fiber problem to
two geometric obligations. The same exponent works for all admissible
angles and every projected target value. -/
theorem bound_of_boundaries (score : ℕ → ℕ → ℕ) (hscore : Primrec₂ score)
    (base : ∀ m q b η D (p : Piece m 0), 0 < b → b ≤ 1 → η ≤ 1 →
      Presentation q b η D p → p.source.encard ≤ (↑((D+2)^(score m q)) : ℕ∞))
    (boundary : ∀ m q k b η D (p : Piece m k), 0 < k → k ≤ q → 0 < b → b ≤ 1 →
      η ≤ FlagRecursion.threshold k b → Presentation q b η D p →
      ∃ P ≤ (D+2)^(score m q), Nonempty (BoundaryData (factored m q) b η p P)) :
    ∃ e : ℕ → ℕ → ℕ, Primrec₂ e ∧
      ∀ m q k b η D (p : Piece m k), k ≤ q → 0 < b → b ≤ 1 →
      η ≤ FlagRecursion.threshold k b → Presentation q b η D p →
      ∀ y, (p.map ⁻¹' {y}).Finite ∧ (p.map ⁻¹' {y}).ncard ≤ (D+2)^e m q := by
  obtain ⟨e, he, hunif⟩ := uniform_bound score hscore
  refine ⟨e, he, ?_⟩
  intro m q k b η D p hk hb hb1 hη hp y
  have H : Geometry (factored m q) score q := by
    constructor
    · rintro b η D f h₁ h₂ h₃ ⟨d⟩
      exact base m q b η D f h₁ h₂ h₃ d
    · rintro k b η D f h₁ h₂ h₃ h₄ h₅ ⟨d⟩
      have hlt := (h₅.trans (FlagRecursion.threshold_le_half _ h₃.le)).trans_lt (half_lt_self h₃)
      exact ⟨d.openMap hlt, boundary m q k b η D f h₁ h₂ h₃ h₄ h₅ d⟩
  exact hunif m q (factored m q) H k hk b η D hb hb1 hη p ⟨hp⟩ y

end SharpLN.FiberDescent
