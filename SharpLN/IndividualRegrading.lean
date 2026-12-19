module

public import SharpLN.IndividualFormats

/-!
# A sharp filtration for the individual presentation measurements

Add a monotone primitive-recursive function of format to the first
index. The same filtration rules then accommodate graph presentations
priced by their largest individual measurement.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN

def individual (A : Assignment) : Assignment :=
  fun n X F D => n ≤ F ∧ A n X (F + Individual.bound F) D

def IndividualGraphs (A : Assignment) : Prop :=
  ∀ n k (C : Cell n) (δ : ℝ) (f : Space n → ℂ),
    Individual.Data C δ f k → A (n+1) (graph C f) (max 2 (max k (n+1))) 1

theorem Rules.individual {A : Assignment} (h : Rules A 0) : Rules (individual A) 0 := by
  constructor
  · exact fun _ _ _ _ hx => hx.1
  · intro n X F D hx
    refine ⟨arity_le (fun _ _ _ _ ha => ha.1) hx, h.closed _ _ _ _ ?_⟩
    have hg : ∀ n X F D, Filtration.individual A n X F D →
        Cost A n X (F+Individual.bound F) (1*D) := by
      intro n X F D hy
      simpa using Cost.atom hy.2
    simpa using change_generators Individual.bound (fun _ => 1) Individual.bound_mono
      monotone_const (fun _ => le_rfl) hg hx
  · exact fun _ _ _ _ hx => h.definable _ _ _ _ hx.2
  · intro n X F D hx
    exact ⟨lnExp_arity (Cost.atom hx), h.contains ((Cost.atom hx).enlarge (Nat.le_add_right ..) le_rfl)⟩

theorem Rules.individual_graphs {A : Assignment} (h : Rules A 0) :
    IndividualGraphs (Filtration.individual A) := by
  intro n k C δ f hx
  let F := max 2 (max k (n+1))
  have hg := hx.graph_budget (F := F) (by omega) (by omega)
  change n+1 ≤ F ∧ A _ _ (F+Individual.bound F) 1
  exact ⟨by omega,h.contains ((Cost.atom (Atoms.ln hg)).enlarge (by omega) le_rfl)⟩

theorem EffectiveLNExp.individual (h : EffectiveLNExp) :
    ∃ A : Assignment, ∃ E U : ℕ → ℕ,
      Rules A 0 ∧ IndividualGraphs A ∧ Primrec E ∧ Monotone E ∧ Primrec U ∧ Monotone U ∧
      (∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)) ∧ CellBounds A E U := by
  obtain ⟨A,E,U,ha,ep,em,up,um,hb,hc⟩ := h
  let u := fun F => F + Individual.bound F
  have hp : Primrec u := Primrec.nat_add.comp .id Individual.bound_primrec
  have hm : Monotone u := fun _ _ hh => Nat.add_le_add hh (Individual.bound_mono hh)
  refine ⟨Filtration.individual A,E ∘ u,U ∘ u,ha.individual,ha.individual_graphs,
    ep.comp hp,em.comp hm,up.comp hp,um.comp hm,fun _ _ _ _ hx => hb _ _ _ _ hx.2,?_⟩
  intro n N F D X hN hx
  obtain ⟨m,hcount,P,hi⟩ := hc n N (u F) D X hN (fun i => (hx i).2)
  exact ⟨m,hcount,P,fun i => ⟨ha.arity _ _ _ _ (hi i),
    ha.closed _ _ _ _ ((Cost.atom (hi i)).enlarge (Nat.le_add_right ..) le_rfl)⟩⟩

end SharpLN.Filtration
