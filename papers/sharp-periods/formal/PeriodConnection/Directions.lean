module

public import PeriodConnection.Drivers

@[expose] public section

/-!
# Coefficient directions and matrix size

A perturbation of all labels is the linear combination of the
individual monomial perturbations. Count states and coefficients
by enclosing the exponent simplex in a cube.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


variable {m d q : ℕ}

def direction (j : Slot m d q) : Coeffs m d q := coefficients d (units j)

theorem direction_poly (j : Slot m d q) : poly (direction j) = units j :=
  funext (poly_rep _ (units_degree j))

theorem direction_eval (j : Slot m d q) (i : Fin q) (a : Power m d) :
    direction j i a = if (i,a) = j then 1 else 0 := extract_units j (i,a)

theorem directions (v : Coeffs m d q) : v = ∑ j, flatten v j • direction j := by
  funext i a
  simp [direction_eval, flatten, mul_ite]

theorem powers_le (m d : ℕ) : Fintype.card (Power m d) ≤ (d+1)^m := by
  have he (e : Power m d) (i : Fin m) : e.1 i ≤ d := by
    apply le_trans _ e.2
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  let f : Power m d → Fin m → Fin (d+1) := fun e i => ⟨e.1 i, Nat.lt_succ_of_le (he e i)⟩
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa using Fintype.card_le_of_injective f hi

def count (m d q : ℕ) := (cutoff m d q + 1)^m

theorem states_le (m d q : ℕ) : Fintype.card (States m d q) ≤ count m d q :=
  powers_le m (cutoff m d q)

theorem rows_le (m d q : ℕ) : Fintype.card (Key m d q) ≤ q * count m d q := by
  simpa [Key, Slot] using Nat.mul_le_mul_left q (states_le m d q)

def limit (m d q : ℕ) :=
  (2+q*count m d q) * (1+2*cutoff m d q)

theorem bill_le (m d q : ℕ) : Pivot.bill m d q ≤ limit m d q := by
  have h := rows_le m d q
  have h' : excess m d q ≤ cutoff m d q := Nat.mul_le_mul_right d (by omega)
  unfold Pivot.bill Pivot.fee Pivot.price limit
  calc
    _ ≤ (2+q*count m d q) + (2*cutoff m d q)*(2+q*count m d q) :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring

end SharpPeriods.Connection
