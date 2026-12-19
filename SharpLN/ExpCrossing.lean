module

public import SharpLN.ExpCrossingTop
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Transverse curves and the exponential graph

For unrestricted exponentiation the form `dy - y dx` in Theorem 6.4
has a global positive integrating factor. The rescaled coordinate
`exp (-x) * y` has nonzero derivative everywhere on any transverse
curve. Its level 1 is precisely the exponential graph. This argument
does not need a classification of connected one-manifolds.

The prefix theorems work for any finite number of graph equations and
any other coordinates. The hypotheses on a piece describe the two
possibilities after dropping the last equation.
-/

@[expose] public section

noncomputable section

namespace SharpLN.ExpCrossing

open Set

set_option autoImplicit false

variable {X : Type*}

/-- Global first integral of the distribution `dy - y dx = 0`. -/
def coordinate (x y : X → ℝ) (p : X) : ℝ := Real.exp (-x p) * y p

theorem level_one (x y : X → ℝ) (p : X) : coordinate x y p = 1 ↔ y p = Real.exp (x p) := by
  rw [coordinate, Real.exp_neg, inv_mul_eq_iff_eq_mul₀ (Real.exp_ne_zero _), mul_one]

/-- At every point, the differential of the first integral is a positive
multiple of the contact form, independently of any other coordinates. -/
theorem derivative_coordinate {x y : ℝ → ℝ} {a b t : ℝ}
    (hx : HasStrictDerivAt x a t) (hy : HasStrictDerivAt y b t) :
    HasStrictDerivAt (coordinate x y) (Real.exp (-x t) * (b - y t * a)) t := by
  unfold coordinate
  convert hx.neg.exp.mul hy using 1
  simp only [Pi.neg_apply]
  ring

/-- At actual crossings the ordinary discrepancy has the same
differential as the contact form. -/
theorem derivative_at_crossing {x y : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (he : y t = Real.exp (x t)) :
    HasDerivAt (fun s => y s - Real.exp (x s)) (b - y t * a) t := by
  rw [he]
  exact hy.sub hx.exp

variable [TopologicalSpace X] {x y : X → ℝ}

/-- The rows `x,y` on a transverse one-manifold. The chart direction
and sign may vary from point to point. -/
def Transverse (x y : X → ℝ) : Prop :=
  ∀ p : X, ∃ (e : OpenPartialHomeomorph ℝ X) (t : ℝ), t ∈ e.source ∧ e t = p ∧
    ∃ a b : ℝ, HasStrictDerivAt (x ∘ e) a t ∧ HasStrictDerivAt (y ∘ e) b t ∧
      b - y p * a ≠ 0

theorem Transverse.regular (h : Transverse x y) : Regular (coordinate x y) := by
  intro p
  obtain ⟨e, t, ht, rfl, a, b, hx, hy, hn⟩ := h p
  exact ⟨e, t, ht, rfl, _, mul_ne_zero (Real.exp_ne_zero _) hn, derivative_coordinate hx hy⟩

/-- Any two crossings in one connected component are the same point. -/
theorem Transverse.unique [T2Space X] (h : Transverse x y) {p z : X}
    (hz : z ∈ connectedComponent p) (hp : y p = Real.exp (x p)) (he : y z = Real.exp (x z)) :
    z = p :=
  h.regular.injective_component hz ((level_one x y z).mpr he |>.trans ((level_one x y p).mpr hp).symm)

/-- Every crossing can be charged to a distinct component. -/
theorem Transverse.count [T2Space X] (h : Transverse x y) :
    {p | y p = Real.exp (x p)}.encard ≤ ENat.card (ConnectedComponents X) := by
  simpa only [level_one] using h.regular.fiber_bound 1

variable {r : ℕ}

/-- Impose just the first `k` exponential graph equations. -/
def prefixSet (x y : Fin r → X → ℝ) (k : ℕ) : Set X :=
  {p | ∀ j : Fin r, j.val < k → y j p = Real.exp (x j p)}

omit [TopologicalSpace X] in
theorem prefix_succ (x y : Fin r → X → ℝ) (j : Fin r) :
    prefixSet x y (j.val + 1) = prefixSet x y j.val ∩ {p | y j p = Real.exp (x j p)} := by
  ext p
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h, he⟩ i hi
    by_cases hh : i.val < j.val
    · exact h i hh
    · have : i = j := Fin.ext (by omega)
      subst i
      exact he

theorem isClosed_prefix {x y : Fin r → X → ℝ} (hx : ∀ i, Continuous (x i))
    (hy : ∀ i, Continuous (y i)) (k : ℕ) : IsClosed (prefixSet x y k) := by
  simp only [prefixSet, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (hy j) (hx j).rexp

/-- A zero-dimensional piece or a one-dimensional transverse piece,
after dropping row `j`. -/
def TransversePiece (x y : Fin r → X → ℝ) (j : Fin r) (T : Set X) : Prop :=
  let M := T ∩ prefixSet x y j.val
  TotallyDisconnectedSpace M ∨ Transverse (fun p : M => x j p) (fun p : M => y j p)

/-- The intersection with the current prefix injects into the components
of the intersection with the previous prefix. -/
theorem prefix_piece_bound [T2Space X] {x y : Fin r → X → ℝ} {j : Fin r} {T : Set X}
    (h : TransversePiece x y j T) :
    (T ∩ prefixSet x y (j.val + 1)).encard ≤ ENat.card (ConnectedComponents ↥(T ∩ prefixSet x y j.val)) := by
  let M := T ∩ prefixSet x y j.val
  let E := {p | y j p = Real.exp (x j p)}
  rw [prefix_succ, ← inter_assoc]
  change (M ∩ E).encard ≤ ENat.card (ConnectedComponents M)
  let inc : ↥(M ∩ E) → M := fun p => ⟨p.val, p.2.1⟩
  have hi : Function.Injective (ConnectedComponents.mk ∘ inc) := by
    intro p z he
    have hz : inc p ∈ connectedComponent (inc z) := ConnectedComponents.coe_eq_coe'.mp he
    suffices inc p = inc z from Subtype.ext (congrArg (fun y : M => y.val) this)
    rcases h with h | h
    · let _ := h
      simpa only [connectedComponent_eq_singleton, mem_singleton_iff] using hz
    · exact h.unique hz z.2.2 p.2.2
  exact ENat.card_le_card_of_injective hi

end SharpLN.ExpCrossing
