module

public import SharpLN.OriginalCost

/-!
# Sharp costs of the original LN graphs

The same definable sets have a sharp filtration at the original
charge, with a single integer rounding of the real format plus
the extension cost. An unattained infimum also suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN

def OriginalGraphs (A : Assignment) : Prop :=
  ∀ n k (C : Cell n) (δ : ℝ) (f : Space n → ℂ),
    OriginalCost.AtMost C δ f k → A (n+1) (graph C f) (max 2 (max k (n+1))) 1

theorem OriginalGraphs.presentation {A : Assignment} (h : OriginalGraphs A) {n : ℕ}
    {C : Cell n} {δ t : ℝ} {f : Space n → ℂ} (hg : OriginalCost.Graph C δ f t) :
    A (n+1) (graph C f) (max 2 (max ⌈t + 1/(1-δ)⌉₊ (n+1))) 1 :=
  h _ _ _ _ _ hg.atMost

def EffectiveOriginalLNExp : Prop :=
  ∃ A : Assignment, ∃ E U : ℕ → ℕ,
    Rules A 0 ∧ OriginalGraphs A ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
    (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U

private theorem offset_one {A : Assignment} (h : Rules A 0) : Rules A 1 :=
  ⟨h.arity,h.closed,h.definable,fun _ _ _ _ hx => h.contains (exp_retain (Cost.atom hx))⟩

theorem IndividualGraphs.original {A : Assignment} (h : IndividualGraphs A) (ha : Rules A 0) :
    OriginalGraphs (shifted A) := by
  intro n k C δ f hg
  obtain ⟨t,ht,hk⟩ := hg.exists_graph
  have hb := h _ _ _ _ _ ht.individual
  exact ⟨by omega,ha.closed _ _ _ _ ((Cost.atom hb).enlarge (by omega) le_rfl)⟩

theorem EffectiveLNExp.original (h : EffectiveLNExp) : EffectiveOriginalLNExp := by
  obtain ⟨A,E,U,ha,hi,ep,em,up,um,hb,hc⟩ := h.individual
  refine ⟨shifted A,fun F => E (F+1),fun F => U (F+1),(offset_one ha).shifted,hi.original ha,
    ep.comp Primrec.succ,fun _ _ hh => em (Nat.add_le_add_right hh 1),
    up.comp Primrec.succ,fun _ _ hh => um (Nat.add_le_add_right hh 1),
    fun _ _ _ _ hx => hb _ _ _ _ hx.2,?_⟩
  intro n N F D X hN hx
  obtain ⟨m,hcount,P,hi⟩ := hc n N (F+1) D X hN (fun i => (hx i).2)
  exact ⟨m,hcount,P,fun i => ⟨ha.arity _ _ _ _ (hi i),
    ha.closed _ _ _ _ ((Cost.atom (hi i)).enlarge (Nat.le_add_right _ 1) le_rfl)⟩⟩

theorem EffectiveOriginalLNExp.integer (h : EffectiveOriginalLNExp) : EffectiveLNExp := by
  obtain ⟨A,E,U,ha,_,h⟩ := h
  exact ⟨A,E,U,ha,h⟩

theorem original_iff_integer : EffectiveOriginalLNExp ↔ EffectiveLNExp :=
  ⟨EffectiveOriginalLNExp.integer,EffectiveLNExp.original⟩

end SharpLN.Filtration
