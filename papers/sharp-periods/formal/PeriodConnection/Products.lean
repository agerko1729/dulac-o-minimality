module

public import PeriodConnection.Shape

@[expose] public section

/-!
# Product bounds for labeled polynomials

Use separate degree bounds for the parameter and the fiber.
The bound covers products such as the volume numerator.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Connection

open scoped BigOperators

open Finset


namespace Shape

variable {σ ι : Type} {m d a : ℕ}

theorem prod (s : Finset ι) {t : ι → Input σ → Poly m} (h : ∀ i ∈ s, Shape (t i) d a) :
    Shape (fun z => ∏ i ∈ s, t i z) (s.card*d) (s.card*a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (constant (σ := σ) (a := 0) (d := 0) (1 : Poly m) (by simp))
  | @insert i s hi ih =>
    have he (b : ℕ) : (insert i s).card*b = b+s.card*b := by
      rw [card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm]
    simpa only [prod_insert hi, he] using (h i (mem_insert_self ..)).mul
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Shape

end SharpPeriods.Connection
