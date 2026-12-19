module

public import SharpPfaffian.Extension.Cells
public import SharpLN.PrimitivePolynomial

@[expose] public section

/-!
# Filtrations in an arbitrary expansion of the real field

Separate the generators of the expansion from auxiliary sets that
receive a sharp cost. Each generator keeps its exact cost, and every
auxiliary set must already be expressible from the generators.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {L A B : Assignment} {n F D : ℕ} {X : Set (RealSpace n)}

/-- Auxiliary generators introduce no new sets. -/
def Conservative (A L : Assignment) : Prop :=
  ∀ n X F D, A n X F D → Expressible L X

theorem Conservative.cost (hA : Conservative A L) (h : Cost A n X F D) : Expressible L X := by
  induction h with
  | atom h => exact hA _ _ _ _ h
  | poly p => exact ⟨_, _, Cost.poly p⟩
  | enlarge _ _ _ ih => exact ih
  | compl _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.compl⟩
  | project _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.project⟩
  | first _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.first⟩
  | last _ ih => obtain ⟨_, _, h⟩ := ih; exact ⟨_, _, h.last⟩
  | union _ _ ih ih' =>
    obtain ⟨_, _, hx⟩ := ih
    obtain ⟨_, _, hy⟩ := ih'
    exact ⟨_, _, hx.union hy⟩
  | inter _ _ ih ih' =>
    obtain ⟨_, _, hx⟩ := ih
    obtain ⟨_, _, hy⟩ := ih'
    exact ⟨_, _, hx.inter hy⟩

theorem exact_cost (h : ∀ n X F D, A n X F D → Cost B n X F D) (hx : Cost A n X F D) :
    Cost B n X F D := by
  have ha : ∀ k Y a b, A k Y a b → Cost B k Y (a + 0) (1*b) := by simpa using h
  simpa using change_generators (fun _ => 0) (fun _ => 1)
    monotone_const monotone_const (fun _ => le_rfl) ha hx

theorem cost_closed (h : Cost (Cost A) n X F D) : Cost A n X F D :=
  exact_cost (fun _ _ _ _ hx => hx) h

/-- Degree zero is reserved for the two constant truth values. -/
def TrivialAtZero (L : Assignment) : Prop :=
  ∀ n X F, L n X F 0 → X = ∅ ∨ X = univ

theorem trivial_cost (hL : TrivialAtZero L) : TrivialAtZero (Cost L) := by
  have aux {n F D : ℕ} {X : Set (RealSpace n)} (h : Cost L n X F D) :
      D = 0 → X = ∅ ∨ X = univ := by
    induction h with
    | atom h => rintro rfl; exact hL _ _ _ h
    | poly p =>
      intro hd
      rcases (zeros p).eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact .inl he
      right
      apply eq_univ_of_forall
      intro y
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd] at hx ⊢
      simpa only [zeros, mem_ofPred_eq, MvPolynomial.eval_C] using hx
    | enlarge _ _ _ ih => intro h; exact ih (by omega)
    | compl _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | project _ ih =>
      intro h
      rcases ih h with he | he
      · left; simp [he]
      · right
        rw [he]
        exact eq_univ_of_forall fun y => ⟨Fin.snoc y 0, mem_univ _, Fin.init_snoc _ _⟩
    | first _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | last _ ih => intro h; rcases ih h with he | he <;> simp [he]
    | union _ _ ih ih' =>
      intro h
      rcases ih (by omega) with he | he <;> rcases ih' (by omega) with hf | hf <;> simp [he, hf]
    | inter _ _ ih ih' =>
      intro h
      rcases ih (by omega) with he | he <;> rcases ih' (by omega) with hf | hf <;> simp [he, hf]
  exact fun _ _ _ h => aux h rfl

/-- Bounds for components and sharp cylindrical decompositions. -/
structure Sharp (L A : Assignment) (H : ℕ → ℕ) : Prop where
  mono : Monotone H
  arity : ∀ n X F D, Cost A n X F D → n ≤ F
  zero : TrivialAtZero (Cost A)
  generators : ∀ n X F D, L n X F D → Cost A n X F D
  conservative : Conservative A L
  cells : CellEstimate (Cost A) H H

variable {H : ℕ → ℕ}

theorem Sharp.expressible (h : Sharp L A H) (X : Set (RealSpace n)) :
    Expressible A X ↔ Expressible L X := by
  constructor
  · rintro ⟨_, _, hx⟩
    exact h.conservative.cost hx
  · rintro ⟨F, D, hx⟩
    exact ⟨F, D, exact_cost h.generators hx⟩

theorem Sharp.components (h : Sharp L A H) (hx : Cost A n X F D) :
    b₀ X ≤ (↑((D+2)^(2*H F)) : ℕ∞) :=
  h.cells.components hx

/-- A primitive-recursive format bound gives primitive-recursive
lists of coefficients for the bounding polynomials. -/
def Effective (L : Assignment) : Prop :=
  ∃ A H, Primrec H ∧ Sharp L A H

theorem Effective.components (h : Effective L) : ComponentBound (Cost L) := by
  obtain ⟨A, H, hp, hh⟩ := h
  exact ⟨fun F => 2*H F, Primrec.nat_mul.comp (.const 2) hp,
    fun _ _ hab => Nat.mul_le_mul_left 2 (hh.mono hab),
    fun _ _ _ _ hx => hh.components (exact_cost hh.generators hx)⟩

end SharpLN.Extension
