module

public import PeriodConnection.Coefficients

@[expose] public section

/-!
# The image of a polynomial matrix at a degree cutoff

Record actual polynomial multipliers. A degree bound on the
multipliers gives a finite coefficient matrix for specialization.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset MvPolynomial


variable {m q : ℕ} {τ : Type} [Fintype τ]

abbrev Rows (m q : ℕ) := Fin q → Poly m

def combine (G : τ → Rows m q) (b : τ → Poly m) : Rows m q :=
  ∑ i, b i • G i

theorem combine_mul (G : τ → Rows m q) (b : τ → Poly m) (r : Poly m) :
    combine G (fun j => r*b j) = r • combine G b := by
  simp only [combine, Finset.smul_sum, mul_smul]

theorem combine_coord (G : τ → Rows m q) (b : τ → Poly m) (i : Fin q) :
    combine G b i = ∑ j, b j * G j i := by
  simp only [combine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def image (G : τ → Rows m q) (k : ℕ) : Submodule ℝ (Rows m q) where
  carrier := {x | ∃ b : τ → Poly m, (∀ j, (b j).totalDegree ≤ k) ∧ combine G b = x}
  zero_mem' := ⟨0, by simp, by simp [combine]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, fun j => (totalDegree_add _ _).trans (max_le (ha j) (hb j)),
      by simp only [combine, Pi.add_apply, add_smul, sum_add_distrib]⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨r • a, fun j => (totalDegree_smul_le r (a j)).trans (ha j),
      by simp only [combine, Pi.smul_apply, smul_assoc, Finset.smul_sum]⟩

theorem image_mul {G : τ → Rows m q} {x : Rows m q} {k t : ℕ}
    (hx : x ∈ image G k) {r : Poly m} (hr : r.totalDegree+k ≤ t) : r • x ∈ image G t := by
  obtain ⟨b, hb, rfl⟩ := hx
  exact ⟨fun j => r*b j, fun j =>
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left (hb j) _).trans hr), combine_mul _ _ _⟩

theorem image_column (G : τ → Rows m q) (i : τ) : G i ∈ image G 0 := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [h]
  · simp [combine, ite_smul]

end SharpPeriods.Connection
