module

public import SharpLN.Regrading
public import SharpLN.PresentationCosts

/-!
# From costs of presentations to the sharp filtration

Take the sharp closure of geometric presentations together with the
named graphs. Assuming bounds for one block and for compatible cells,
the bounded-depth conversion controls the increase in costs.

This is the formal implication at the end of §§9–10. Construction
of the input presentations and their cells is still open.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

open LN Filtration

def seeds (P : Assignment) : Assignment :=
  fun n X F D => Atoms 1 n X F D ∨ (n ≤ F ∧ 0 < D ∧ P n X F D)

variable {P : Assignment} {u v E U : ℕ → ℕ}

theorem rules (h : LocalBounds (seeds P) P u v)
    (hp : ∀ n X F D, P n X F D → Definable X) : Rules (Cost (seeds P)) 1 := by
  constructor
  · exact fun _ _ _ _ hx => arity_le h.arity hx
  · intro n X F D hx
    have hg : ∀ n X F D, Cost (seeds P) n X F D → Cost (seeds P) n X (F+0) (1*D) := by
      intro n X F D ha
      simpa using ha
    simpa using change_generators (fun _ => 0) (fun _ => 1) monotone_const
      monotone_const (fun _ => le_rfl) hg hx
  · exact fun _ _ _ _ hx => hp _ _ _ _ (cost_presentation h hx)
  · exact fun _ _ _ _ ha => Cost.atom (Or.inl ha)

/-- Polynomial overhead with an arbitrary number of input sets. -/
private theorem scale (N D j e : ℕ) :
    (N+(D+2)^j+2)^e ≤ (N+D+2)^((j+2)*(e+1)) := by
  have a : 1 ≤ (N+D+2)^j := Nat.one_le_pow _ _ (by omega)
  have b := Nat.pow_le_pow_left (show D+2 ≤ N+D+2 by omega) j
  have c := Nat.mul_le_mul_right (N+2) a
  have d : N+3 ≤ (N+D+2)^2 := by
    rw [pow_two]
    have hd := Nat.mul_le_mul_right (N+D+2) (show 2 ≤ N+D+2 by omega)
    omega
  have hs : N+(D+2)^j+2 ≤ (N+D+2)^(j+2) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul_left _ d)
    rw [show N+3 = N+2+1 by omega, Nat.mul_add, mul_one]
    omega
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by positivity) (by omega))

def cellFormat (u v U : ℕ → ℕ) (F : ℕ) : ℕ :=
  F + U (finalBudget u v F).1

theorem sharp_cells (h : LocalBounds (seeds P) P u v) (hc : CellBounds P E U) :
    CellBounds (Cost (seeds P)) (exponent u v E) (cellFormat u v U) := by
  intro n N F D X hN hx
  let K := (finalBudget u v F).1
  let j := (finalBudget u v F).2
  have hn := arity_le h.arity (hx ⟨0, hN⟩)
  obtain ⟨m, hm, C, hw⟩ := hc n N K ((D+2)^j) X hN (fun i => cost_presentation h (hx i))
  refine ⟨m, hm.trans (scale N D j (E K)), C, ?_⟩
  intro i
  have hd : ((D+2)^j+2)^E K ≤ (D+2)^exponent u v E F := by
    simpa only [zero_add, exponent] using scale 0 D j (E K)
  have hpart := h.enlarge (hw i) (Nat.le_add_left (U K) F) hd
  exact Cost.atom (Or.inr ⟨hn.trans (Nat.le_add_right _ _), by positivity, hpart⟩)

/-- A sufficient presentation criterion for the entire assertion of
Theorem 1.2. The four primitive recursive majorants depend only
on format. Neither a bound on Boolean depth nor an estimate for
all quantified formulas is included among the hypotheses. -/
theorem of_presentations (h : LocalBounds (seeds P) P u v)
    (hp : ∀ n X F D, P n X F D → Definable X)
    (hu : Primrec u) (hv : Primrec v) (hmu : Monotone u) (hmv : Monotone v)
    (hE : Primrec E) (hU : Primrec U) (hmE : Monotone E) (hmU : Monotone U)
    (hc : CellBounds P E U) : EffectiveLNExp := by
  have hpr : Primrec (cellFormat u v U) :=
    Primrec.nat_add.comp .id (hU.comp (Primrec.fst.comp (finalBudget_primrec hu hv)))
  have hm : Monotone (cellFormat u v U) := fun _ _ hh =>
    Nat.add_le_add hh (hmU (finalBudget_mono hmu hmv hh).1)
  exact regrade_of_decomposition (rules h hp) (exponent_primrec hu hv hE)
    (exponent_mono hmu hmv hmE) hpr hm (sharp_cells h hc)

end SharpLN.Presentation
