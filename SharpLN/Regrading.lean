module

public import SharpLN.Cells

/-!
# Target for Theorem 1.2 and the cost of the last extension

`EffectiveLNExp` specifies the target, including the cost of individual
cells. We prove the step bringing the format of the exponential graph
from three to two, assuming a sharp filtration with decomposition at
the initial costs. The hypothesis still requires a construction.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN

/-- All sharp operations, including increasing the indices, together
with exactly the named definable sets. Exhaustion follows from
`contains` and `definable_iff_offset_one` for offsets 0 and 1. -/
structure Rules (A : Assignment) (offset : ℕ) : Prop where
  arity : ∀ n X F D, A n X F D → n ≤ F
  closed : ∀ n X F D, Cost A n X F D → A n X F D
  definable : ∀ n X F D, A n X F D → Definable X
  generators : ∀ n X F D, Atoms offset n X F D → A n X F D

theorem Rules.contains {A : Assignment} {offset n F D : ℕ} {X : Set (RealSpace n)}
    (h : Rules A offset) (hX : Cost (Atoms offset) n X F D) : A n X F D := by
  apply h.closed
  have hg : ∀ n X F D, Atoms offset n X F D → Cost A n X (F+0) (1*D) := by
    intro n X F D hx
    simpa using Cost.atom (h.generators n X F D hx)
  simpa using change_generators (fun _ => 0) (fun _ => 1) monotone_const
    monotone_const (fun _ => le_rfl) hg hX

theorem Rules.exhaustive {A : Assignment} {n : ℕ} (h : Rules A 0) (X : Set (RealSpace n)) :
    (∃ F D, A n X F D) ↔ Definable X :=
  ⟨fun ⟨f, d, hx⟩ => h.definable n X f d hx, fun ⟨f, d, hx⟩ => ⟨f, d, h.contains hx⟩⟩

/-- The arity condition prevents a shifted cell of full ambient
dimension from entering below its dimension. -/
def shifted (A : Assignment) : Assignment :=
  fun n X F D => n ≤ F ∧ A n X (F+1) D

theorem Rules.shifted {A : Assignment} (h : Rules A 1) : Rules (shifted A) 0 := by
  constructor
  · exact fun _ _ _ _ hx => hx.1
  · intro n X F D hx
    refine ⟨arity_le (fun _ _ _ _ ha => ha.1) hx, h.closed _ _ _ _ ?_⟩
    have hg : ∀ n X F D, Filtration.shifted A n X F D → Cost A n X (F+1) (1*D) := by
      intro n X F D hy
      simpa using Cost.atom hy.2
    simpa using change_generators (fun _ => 1) (fun _ => 1) monotone_const
      monotone_const (fun _ => le_rfl) hg hx
  · exact fun _ _ _ _ hx => h.definable _ _ _ _ hx.2
  · intro n X F D hx
    exact ⟨lnExp_arity (Cost.atom hx), h.contains (exp_shift (Cost.atom hx))⟩

/-- The effective sharp filtration assertion for the LN graph
language with unrestricted exponential. All witnesses precede all
quantifiers over the geometry and the presentations. -/
def EffectiveLNExp : Prop :=
  ∃ A : Assignment, ∃ E U : ℕ → ℕ,
    Rules A 0 ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
    (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U

theorem EffectiveLNExp.components (h : EffectiveLNExp) : LNExpBound := by
  obtain ⟨A, E, U, ha, hp, hm, _, _, hb, _⟩ := h
  exact ⟨E, hp, hm, fun n X F D hx => hb n X F D (ha.contains hx)⟩

/-- Sharp cells at the unshifted costs suffice. The same exponent
`2 * E (F+1)` works for component counts, cell counts and costs. -/
theorem regrade_of_decomposition {A : Assignment} (h : Rules A 1)
    {E U : ℕ → ℕ} (hE : Primrec E) (hm : Monotone E) (hU : Primrec U) (hu : Monotone U)
    (hc : CellBounds A E U) : EffectiveLNExp := by
  refine ⟨shifted A, fun F => 2*E (F+1), fun F => U (F+1), h.shifted,
    Primrec.nat_mul.comp (.const _) (hE.comp Primrec.succ), ?_, hU.comp Primrec.succ,
    ?_, ?_, ?_⟩
  · exact fun _ _ hh => Nat.mul_le_mul_left 2 (hm (Nat.add_le_add_right hh 1))
  · exact fun _ _ hh => hu (Nat.add_le_add_right hh 1)
  · exact fun _ _ _ _ hx => hc.components hx.2
  · intro n N F D X hN hx
    obtain ⟨m, hcount, P, hp⟩ := hc n N (F+1) D X hN (fun i => (hx i).2)
    have he : E (F+1) ≤ 2*E (F+1) := by omega
    refine ⟨m, hcount.trans (Nat.pow_le_pow_right (by omega) he), P, ?_⟩
    intro i
    exact ⟨h.arity _ _ _ _ (hp i), h.closed _ _ _ _
      ((Cost.atom (hp i)).enlarge (Nat.le_add_right _ 1) (Nat.pow_le_pow_right (by omega) he))⟩

end SharpLN.Filtration
