module

public import SharpPfaffian.Pfaffian.Claims
public import SharpPfaffian.Chain.Conversion

@[expose] public section

/-!
# From the tower to the specified language

All changes of language here carry over the exact atom pairs.
In particular the single filtration for a family with a common
comparison still charges every other analytic witness by its data.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower


variable {A L : Assignment} {H : ℕ → ℕ}

theorem complete_filtration (hp : Primrec H) (hs : Sharp L A H) :
    Full L (Cost A) (fun F => 2*H F) H := by
  have he : Primrec (fun F => 2*H F) := Primrec.nat_mul.comp (.const 2) hp
  refine ⟨he, fun _ _ h => Nat.mul_le_mul_left 2 (hs.mono h), hp, hs.mono,
    primitive_polynomial he, primitive_polynomial hp, hs.arity, hs.zero,
    fun _ _ _ _ hx => cost_closed hx, hs.exhaustive, hs.generators,
    fun _ _ _ _ hx => hs.components hx, ?_⟩
  intro n N F D X hn hx
  obtain ⟨m, hm, P, hc⟩ := hs.cells_in X hn hx
  have he' : H F ≤ 2*H F := by omega
  exact ⟨m, hm.trans (Nat.pow_le_pow_right (by omega) he'), P,
    fun i => ⟨(hc i).1.enlarge le_rfl (Nat.pow_le_pow_right (by omega) he'), (hc i).2⟩⟩

theorem atoms_transfer (h : Sharp LNGraphs A H) {n F D : ℕ} {X : Set (RealSpace n)}
    (hx : Pfaffian.Atoms n X F D) :
    Triangular.adjoin A (Extension.Chain.Graphs A) n X F D := by
  cases hx with
  | ln hb => exact .inl (h.generators _ _ _ _ hb)
  | pf g hg => exact .inr (g.charged_graph (Witness.change_base h.generators hg))

theorem conversion (h : Sharp LNGraphs A H) (T : System A)
    (hl : ∀ n X F D, L n X F D → Pfaffian.Atoms n X F D) :
    Conversion T L Extension.Chain.total := by
  have hg := Extension.Chain.conversion T
  exact ⟨fun _ _ _ _ hx => hg.arity _ _ _ _ (atoms_transfer h (hl _ _ _ _ hx)),
    fun _ _ _ hx => hg.zero _ _ _ (atoms_transfer h (hl _ _ _ _ hx)),
    fun _ _ _ _ hx => hg.atom _ _ _ _ (atoms_transfer h (hl _ _ _ _ hx))⟩

theorem from_tower (ht : HasTower) (hl : ∀ n X F D, L n X F D → Pfaffian.Atoms n X F D) :
    General L ∧ Prescribed L := by
  constructor
  · obtain ⟨A, H, _, hs, ⟨T⟩⟩ := ht
    obtain ⟨B, E, hp, hb⟩ := (conversion hs T hl).effective
      Extension.Chain.total_primrec Extension.Chain.total_mono
    exact ⟨_, _, _, complete_filtration hp hb⟩
  · intro A H hs T C hd hc
    obtain ⟨B, E, hp, hb, he⟩ := (conversion hs T hl).prescribed
      Extension.Chain.total_primrec Extension.Chain.total_mono hc
      (fun n X k h => (SharpPeriods.Language.definable_iff X).mp (hd n X k h))
    exact ⟨_, _, _, complete_filtration hp hb, he⟩

theorem unrestricted_of_tower (ht : HasTower) : Unrestricted :=
  ⟨fun s => ⟨fun _ => named_iff s, ht, from_tower ht (fun _ _ _ _ h => chosen_sub s h)⟩,
    fun _ => generators_iff, from_tower ht (fun _ _ _ _ h => h)⟩


end SharpLN.Pfaffian
