module

public import SharpLN.Filtration

@[expose] public section

/-!
# Translation of a bounded family of sharp expressions

A cost polynomial for positive-degree atoms is sufficient.
To estimate a single expression of degree D, charge its leaves
linearly using a multiplier evaluated at D. Cylinders and all
Boolean operations then have their exact sharp costs.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration Set

namespace Tower

variable {A B : Assignment} {F D K M : ℕ}

/-- Local version of the change-of-generators estimate. All leaf
costs are checked at or below the original expression's pair. -/
theorem translate (hp : 1 ≤ M)
    (h : ∀ n X f d, A n X f d → f ≤ F → d ≤ D → Cost B n X (f+K) (M*d))
    {n f d : ℕ} {X : Set (RealSpace n)} (hx : Cost A n X f d) (hf : f ≤ F) (hd : d ≤ D) :
    Cost B n X (f+K) (M*d) := by
  induction hx with
  | atom hx => exact h _ _ _ _ hx hf hd
  | poly p =>
    exact (Cost.poly p).enlarge (by omega) (Nat.le_mul_of_pos_left _ hp)
  | enlarge _ h₁ h₂ ih =>
    exact (ih (h₁.trans hf) (h₂.trans hd)).enlarge (Nat.add_le_add_right h₁ _)
      (Nat.mul_le_mul_left _ h₂)
  | compl _ ih => exact (ih hf hd).compl
  | project _ ih => exact (ih hf hd).project
  | first _ ih => exact (ih (by omega) hd).first.enlarge (by omega) le_rfl
  | last _ ih => exact (ih (by omega) hd).last.enlarge (by omega) le_rfl
  | union _ _ ih ih' =>
    exact ((ih (by omega) (by omega)).union (ih' (by omega) (by omega))).enlarge
      (by omega) (by rw [Nat.mul_add])
  | inter _ _ ih ih' =>
    exact ((ih (by omega) (by omega)).inter (ih' (by omega) (by omega))).enlarge
      (by omega) (by rw [Nat.mul_add])

theorem constant_cost {n : ℕ} {X : Set (RealSpace n)} (hn : n ≤ F) (he : X = ∅ ∨ X = univ) :
    Cost A n X F 0 := by
  have hz : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
  have ht : Cost A n univ F 0 := by
    simpa [hz] using (Cost.poly (A := A) (0 : MvPolynomial (Fin n) ℝ)).enlarge hn le_rfl
  rcases he with rfl | rfl
  · simpa using ht.compl
  · exact ht

end Tower

end SharpLN.Extension
