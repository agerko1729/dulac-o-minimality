module

public import SharpLN.OrdinaryBundle
public import SharpLN.OrdinaryCosts
public import SharpLN.HigherFibers
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

/-!
# The remaining semialgebraic covering problem

A polynomial matrix is injective on all possible tangent
directions of a tested set. The proposed covering uses
charts with a common projected angle on each piece.
This geometric condition is independent of the return map.
-/

namespace SharpLN.Ordinary

open Set Function FiberDescent
open scoped ContDiff

noncomputable section

set_option autoImplicit false

variable {m q : ℕ}

/-- Every differential of an equation vanishing on the set kills the direction. -/
def Possible (S : Set (E m)) (x v : E m) : Prop :=
  ∀ f : E m → ℝ, DifferentiableAt ℝ f x → (∀ y ∈ S, f y = 0) → fderiv ℝ f x v = 0

def FullRank (P : Bundle m q) (S : Set (E m)) : Prop :=
  ∀ x ∈ S, ∀ v, Possible S x v → evaluate P x v = 0 → v = 0

structure Projected (P : Bundle m q) (b : ℝ) (D : ℕ) where
  k : ℕ
  small : k ≤ q
  source : Set (E m)
  locClosed : IsLocallyClosed source
  cost : SignBudget coords source D
  L : E q →L[ℝ] E k
  contract : ∀ v, ‖L v‖ ≤ ‖v‖
  charts : ∀ x : source, Nonempty (TangentChart source x L (evaluate P x.val) b)

def ProjectionBound (p : ℕ → ℕ) : Prop :=
  ∀ (m q B D : ℕ) (P : Bundle m q) (S : Set (E m)),
    m ≤ 4*B → q ≤ 2*B → (∀ i j, (P i j).totalDegree ≤ D) → SignBudget coords S D →
    FullRank P S → ∃ n ≤ (D+2)^p B, ∃ c : Fin n → Projected P (inclination B) ((D+2)^p B),
      S = ⋃ i, (c i).source

structure Ambient (P : Bundle m q) (D : ℕ) (η : ℝ) where
  K : Set (E m)
  compact : IsCompact K
  cost : SignBudget coords K D
  costP : SignBudget matrixCoords {w | w.1 ∈ K ∧ w.2 = evaluate P w.1} D
  H : E m → E q
  A : E m → (E q →L[ℝ] E q)
  smooth : ∀ x ∈ K, ContDiffAt ℝ ∞ H x
  deriv : ∀ x ∈ K, HasStrictFDerivAt H ((A x).comp (evaluate P x)) x
  close : ∀ x ∈ K, ∀ w, ‖A x w - w‖ ≤ η * ‖w‖

variable {P : Bundle m q} {b η : ℝ} {D d : ℕ} (A : Ambient P D η) (c : Projected P b d)

def Ambient.piece : Piece m c.k := ⟨c.source, fun x => c.L (A.H x.val)⟩

def Ambient.present {N : ℕ} (hs : c.source ⊆ A.K) (hD : D ≤ N) (hd : d ≤ N) :
    Presentation q b η N (A.piece c) where
  K := A.K
  compact := A.compact
  included := hs
  locClosed := c.locClosed
  H := A.H
  A := A.A
  B := evaluate P
  L := c.L
  projection := c.contract
  map_eq := rfl
  smooth := A.smooth
  derivative := A.deriv
  continuous_B := (continuous_evaluate P).continuousOn
  close_A := A.close
  charts := c.charts
  piece_cost := budget_mono c.cost hd
  compact_cost := budget_mono A.cost hD
  rule_cost := budget_mono A.costP hD

def fiberExponent (p : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (B : ℕ) :=
  p B+1 + (p B+1+2)*peak e B

theorem fiberExponent_primrec {p : ℕ → ℕ} {e : ℕ → ℕ → ℕ} (hp : Primrec p) (he : Primrec₂ e) :
    Primrec (fiberExponent p e) :=
  Primrec.nat_add.comp (Primrec.succ.comp hp)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.succ.comp hp) (.const 2)) (peak_primrec he))

/-- Cost of full fibers is bounded using the separate projections on the pieces. -/
def AmbientBound (a : ℕ → ℕ) : Prop :=
  ∀ (m q B D : ℕ) (P : Bundle m q) (A : Ambient P D (2*B / (tolerance B + 1 : ℝ)))
    (S : Set (E m)), m ≤ 4*B → q ≤ 2*B → (∀ i j, (P i j).totalDegree ≤ D) →
    SignBudget coords S D → FullRank P S → S ⊆ A.K →
    ∀ y, (S ∩ A.H ⁻¹' {y}).encard ≤ (↑((D+2)^a B) : ℕ∞)

theorem ambient_of_pieces {p : ℕ → ℕ} (hp : Primrec p) (pieces : ProjectionBound p)
    (fibers : FactoredFiberBound) : ∃ a, Primrec a ∧ AmbientBound a := by
  obtain ⟨e,he,h⟩ := fibers
  refine ⟨fiberExponent p e, fiberExponent_primrec hp he, ?_⟩
  intro m q B D P A S hm hq hd hs hr hi y
  obtain ⟨n,hn,c,hc⟩ := pieces m q B D P S hm hq hd hs hr
  let N := (D+2)^(p B+1)
  have hN : (D+2)^p B ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
  have hD : D ≤ N := le_trans (show D ≤ (D+2)^1 by simp)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hS (i) : (c i).source ⊆ A.K := (subset_iUnion (fun j => (c j).source) i).trans (hc ▸ hi)
  let F (i) := (A.piece (c i)).map ⁻¹' {(c i).L y}
  have hb (i : Fin n) : (F i).encard ≤ (↑((N+2)^peak e B) : ℕ∞) := by
    obtain ⟨hf,hf'⟩ := h m q (c i).k _ _ N _ (c i).small (inclination_bounds B).1
      (inclination_bounds B).2 (tolerance_bound ((c i).small.trans hq)) (A.present _ (hS i) hD hN) ((c i).L y)
    have hle := hf'.trans (Nat.pow_le_pow_right (by omega) (le_peak e hm (by omega)))
    exact encard_le_coe_iff_finite_ncard_le.mpr ⟨hf,hle⟩
  let R (i : Fin n) := Subtype.val '' F i
  have ha : S ∩ A.H ⁻¹' {y} ⊆ ⋃ i, R i := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc ▸ hx)
    exact mem_iUnion_of_mem i ⟨⟨x,hi⟩,congrArg (c i).L hx',rfl⟩
  calc
    _ ≤ (⋃ i, R i).encard := encard_mono ha
    _ ≤ ∑ i, (R i).encard := by simpa using Finset.set_encard_biUnion_le Finset.univ R
    _ ≤ ∑ _i : Fin n, (↑((N+2)^peak e B) : ℕ∞) :=
      Finset.sum_le_sum fun i _ => (encard_image_le _ _).trans (hb i)
    _ = (↑(n * (N+2)^peak e B) : ℕ∞) := by simp
    _ ≤ _ := Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (hn.trans hN)).trans
      (cover_cost D (p B+1) (peak e B)))

end
end SharpLN.Ordinary
