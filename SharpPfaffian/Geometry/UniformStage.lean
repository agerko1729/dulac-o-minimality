module

public import SharpPfaffian.Geometry.UniformData
public import SharpPfaffian.Geometry.Schedule

@[expose] public section

/-!
# Uniformly bounded scalar extensions

A schedule applies simultaneously to all base assignments
satisfying the three geometric estimates, to any base rate,
and to any family of the allowed scalar graphs.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {L A T : Assignment} {R : Blocks} {U V u e H : ℕ → ℕ}

theorem cells_grow (h : CellEstimate (Cost A) e u) (hf : ∀ F, u F ≤ U F) (hd : ∀ F, e F ≤ V F) :
    CellEstimate (Cost A) V U := by
  intro n N F D X hN hx
  obtain ⟨m,hm,P,hP⟩ := h _ _ _ _ _ hN hx
  exact ⟨m,hm.trans (Nat.pow_le_pow_right (by omega) (hd F)),P,
    fun i => (hP i).enlarge (hf F) (Nat.pow_le_pow_right (by omega) (hd F))⟩

theorem tabulates_grow (h : Tabulates A R u e) (hf : ∀ F, u F ≤ U F) (hd : ∀ F, e F ≤ V F) :
    Tabulates A R U V :=
  fun _ _ F D hx => table_mono (h _ _ _ _ hx) (hf F) (Nat.pow_le_pow_right (by omega) (hd F))

theorem sharp_of_cells (hc : Charges L R u e) (he : Monotone H)
    (h : CellEstimate (Cost (Seed L R)) H H) : Sharp L (Seed L R) H := by
  refine ⟨he,?_,trivial_cost (fun _ _ _ h => (Nat.lt_irrefl 0 h.1).elim),
    hc.generator,conservative_seed,h⟩
  intro n X F D hx
  refine arity_le ?_ hx
  rintro m Y f d ⟨_,hy | hy⟩
  · exact hc.arity _ _ _ _ hy
  · exact hy.2.1

/-- Uniform stage data, including the separated cell and
presentation bounds for further substitutions. -/
structure Output (L : Assignment) (R : Blocks) (s : Schedule) (H : ℕ → ℕ) : Prop where
  inputs : PresentationData L R s.format (s.next H)
  sharp : Sharp L (Seed L R) (s.next H)
  cells : CellEstimate (Cost (Seed L R)) (s.next H) s.format
  table : Tabulates (Seed L R) R s.format (s.next H)

theorem CellTransfer.schedule (h : CellTransfer) (pu : Primrec u) (mu : Monotone u)
    {r : Rate} (hr : Controlled r) :
    ∃ s : Schedule, ∀ (L : Assignment) (R : Blocks) (H : ℕ → ℕ), Monotone H →
      PresentationData L R u (r H) → Output L R s H := by
  obtain ⟨v,t,pv,mv,ht,he⟩ := h u r pu mu hr
  obtain ⟨s,hf,hs⟩ := (hr.add ht).schedule (Primrec.nat_add.comp pu pv)
    (fun _ _ hx => Nat.add_le_add (mu hx) (mv hx))
  refine ⟨s,fun L R H hH a => ?_⟩
  have hu (F) : u F ≤ s.format F := (Nat.le_add_right _ _).trans (hf F)
  have hv (F) : v F ≤ s.format F := (Nat.le_add_left _ _).trans (hf F)
  have h₁ (F) : r H F ≤ s.next H F := (Nat.le_add_right _ _).trans (hs H hH F)
  have h₂ (F) : t H F ≤ s.next H F := (Nat.le_add_left _ _).trans (hs H hH F)
  obtain ⟨cells,tab⟩ := he L R H hH a
  have hc := cells_grow cells hv h₂
  have hsc (F) : s.format F ≤ s.next H F := s.down _ _
  exact ⟨a.grow hu h₁,sharp_of_cells a.charges (s.next_mono hH)
    (cells_grow hc hsc (fun _ => le_rfl)),hc,tabulates_grow tab hv h₂⟩

/-- Scalar systems may be chosen arbitrarily at each stage. -/
def ScalarSchedule (s : Schedule) (b c d : Parameters) :=
  ∀ (L A T : Assignment) (H : ℕ → ℕ), Sharp L A H → ScalarBase A b c d →
    (∀ n X F D, T n X F D → ScalarGraphs A n X F D) →
    Output (adjoin A T) (RelativeBlocks A) s H

theorem CellTransfer.scalars (h : CellTransfer) (b c d : Parameters) :
    ∃ s : Schedule, ScalarSchedule s b c d := by
  obtain ⟨u,e,pu,mu,he,hi⟩ := scalar_data h b c d
  obtain ⟨s,hs⟩ := h.schedule pu mu he
  exact ⟨s,fun L A T H ha hb ht => hs _ _ H ha.mono (hi L A T H ha hb ht)⟩

end
end SharpLN.Triangular
