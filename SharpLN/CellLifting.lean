module

public import SharpLN.CellCharts
public import SharpLN.BandCosts

@[expose] public section

/-!
# Reinserting coordinates on smaller bases (§8.3 and §9.3)

For the inductively constructed chart of a definable cell, the
preimage of any cell contained in the open projected image is
again a cell. This keeps the original order of the ambient
coordinates. Neither differentiability nor a Lipschitz bound
for the chart inverse is needed.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {n k : ℕ} {B : Set (RealSpace n)}

theorem split_cell {S : Set (RealSpace (n+1))} (h : IsCell S) :
    IsCell (Fin.init '' S) ∧ Above (Fin.init '' S) S := by
  cases h with
  | graph hB hf =>
    rw [(Above.graph hf).projection]
    exact ⟨hB, .graph hf⟩
  | between hB hl hu ho =>
    rw [(Above.between hl hu ho).projection]
    exact ⟨hB, .between hl hu ho⟩

namespace CellChart

variable (c : CellChart B k) {T : Set (RealSpace k)} {P : Set (RealSpace n)}

def lift (V : Set (RealSpace k)) := B ∩ project c.index ⁻¹' V

theorem lift_cost {A : Assignment} {F D G d : ℕ} (hB : Cost A n B F D) (hk : k ≤ G)
    (ht : Cost A k T G d) : Cost A n (c.lift T) (max F (G+n)) (D+(d+2)) :=
  hB.inter (Formula.pullback ht hk (fun i => .inl (c.index i)))

theorem lift_over (hT : T ⊆ project c.index '' B) :
    c.lift T = closure B ∩ project c.index ⁻¹' T := by
  ext x
  exact ⟨fun h => ⟨subset_closure h.1, h.2⟩, fun h => ⟨c.over_image h.1 (hT h.2), h.2⟩⟩

theorem lift_eq_image (hT : T ⊆ project c.index '' B) : c.lift T = c.decode '' T := by
  ext x
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨_, hp, c.recover _ hx⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, he⟩ := c.back (hT hy)
    exact ⟨h, show project c.index (c.decode y) ∈ T from he.symm ▸ hy⟩

theorem lift_compact (hT : T ⊆ project c.index '' B) (ht : IsCompact T) : IsCompact (c.lift T) := by
  rw [c.lift_eq_image hT]
  exact ht.image_of_continuousOn (c.continuous.mono hT)

def liftAbove (P : Set (RealSpace n)) (S : Set (RealSpace (k+1))) :=
  Fin.init ⁻¹' P ∩ project c.extendIndex ⁻¹' S

theorem graph_liftAbove (h : MapsTo (project c.index) P T) (f : RealSpace k → ℝ) :
    c.liftAbove P (sectionGraph T f) = sectionGraph P (f ∘ project c.index) := by
  ext z
  simp only [liftAbove, mem_inter_iff, mem_preimage, sectionGraph, mem_ofPred_eq, c.extendIndex_eq,
    Fin.init_snoc, Fin.snoc_last, Function.comp_apply]
  exact ⟨fun he => ⟨he.1, he.2.2⟩, fun he => ⟨he.1, h he.1, he.2⟩⟩

theorem section_pull (hp : Definable P) (ht : MapsTo (project c.index) P T) {f : RealSpace k → ℝ}
    (hf : SectionOn T f) : SectionOn P (f ∘ project c.index) := by
  refine ⟨hf.1.comp (continuous_project c.index).continuousOn ht, ?_⟩
  rw [← graph_liftAbove c ht]
  obtain ⟨_, _, hp⟩ := hp
  obtain ⟨_, _, hf⟩ := hf.2
  exact ⟨_, _, hp.last.inter (Formula.pullback hf (lnExp_arity hf) (fun i => .inl (c.extendIndex i)))⟩

private def wall (v : Wall k) := v.map (fun f => f ∘ project c.index)

private theorem band_pull (ht : MapsTo (project c.index) P T) (lo hi : Wall k) :
    c.liftAbove P (band T lo hi) = band P (c.wall lo) (c.wall hi) := by
  ext z
  simp only [liftAbove, mem_inter_iff, mem_preimage, band, mem_ofPred_eq, c.extendIndex_eq,
    Fin.init_snoc, Fin.snoc_last]
  by_cases hp : Fin.init z ∈ P
  · cases lo <;> cases hi <;> simp [wall, hp, ht hp]
  · simp [hp]

theorem above_pull (hp : Definable P) (ht : MapsTo (project c.index) P T)
    {S : Set (RealSpace (k+1))} (hs : Above T S) : Above P (c.liftAbove P S) := by
  cases hs with
  | graph hf =>
    rw [graph_liftAbove c ht]
    exact .graph (section_pull c hp ht hf)
  | @between lo hi hl hu ho =>
    rw [band_pull c ht]
    have hw (v : Wall k) (hv : ∀ f ∈ v, SectionOn T f) : ∀ g ∈ c.wall v, SectionOn P g := by
      cases v with
      | none => simp [wall]
      | some f => simpa [wall] using section_pull c hp ht (hv f rfl)
    refine .between (hw lo hl) (hw hi hu) ?_
    cases lo with
    | none => simp [wall]
    | some f =>
      cases hi with
      | none => simp [wall]
      | some g =>
        simpa [wall] using (show ∀ x ∈ P, f (project c.index x) < g (project c.index x) from
          fun x hx => ho f rfl g rfl _ (ht hx))

/-- Chart with the property needed for smaller-base induction. -/
def PreservesCells := ∀ V : Set (RealSpace k), IsCell V → V ⊆ project c.index '' B → IsCell (c.lift V)

theorem lift_extended {V : Set (RealSpace (k+1))} (hc : c.PreservesCells) (hv : IsCell V)
    (ht : Fin.init '' V ⊆ project c.index '' B) : IsCell (c.liftAbove B V) := by
  obtain ⟨hT, hV⟩ := split_cell hv
  let P := c.lift (Fin.init '' V)
  have hP : IsCell P := hc _ hT ht
  have he : c.liftAbove B V = c.liftAbove P V := by
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      refine ⟨⟨hz, project c.extendIndex z, hv, ?_⟩, hv⟩
      rw [c.extendIndex_eq, Fin.init_snoc]
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [he]
  exact (c.above_pull hP.definable (fun _ h => h.2) hV).cell hP

theorem graph_preserves (hc : c.PreservesCells) {f : RealSpace n → ℝ} (hf : SectionOn B f) :
    (c.graphChart hf.1).PreservesCells := by
  intro V hv hsub
  have hsub' : V ⊆ project c.index '' B := by
    intro x hx
    obtain ⟨z, hz, he⟩ := hsub hx
    exact ⟨Fin.init z, hz.1, he⟩
  have he : (c.graphChart hf.1).lift V = sectionGraph (c.lift V) f := by
    ext z
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [he]
  have hp := hc _ hv hsub'
  exact .graph hp (hf.restrict inter_subset_left hp.definable)

theorem band_preserves (hc : c.PreservesCells) {lo hi : Wall n}
    (hl : ∀ f ∈ lo, ContinuousOn f B) (hh : ∀ g ∈ hi, ContinuousOn g B) :
    (c.bandChart hl hh).PreservesCells := by
  intro V hv hsub
  change V ⊆ project c.extendIndex '' band B lo hi at hsub
  have hsub' : Fin.init '' V ⊆ project c.index '' B := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hx
    rw [c.extendIndex_eq, Fin.init_snoc]
    exact mem_image_of_mem _ hz.1
  have he : (c.bandChart hl hh).lift V = c.liftAbove B V := by
    ext z
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hz, hv⟩
      obtain ⟨y, hy, he⟩ := hsub hv
      have he' : y = z := by
        rw [c.extendIndex_eq, c.extendIndex_eq] at he
        have he₁ := congrArg Fin.init he
        simp only [Fin.init_snoc] at he₁
        have he₂ := congrFun he (Fin.last k)
        simp only [Fin.snoc_last] at he₂
        have he₃ : Fin.init y = Fin.init z := by
          rw [← c.recover _ hy.1, ← c.recover _ hz, he₁]
        exact funext (Fin.lastCases he₂ (fun i => congrFun he₃ i))
      exact ⟨he' ▸ hy, hv⟩
  rw [he]
  exact c.lift_extended hc hv hsub'

end CellChart

/-- The coordinate chart may be chosen to lift cells both in
the open image and in its full vertical cylinder. -/
theorem preserving_chart (h : IsCell B) : ∃ k ≤ n, ∃ c : CellChart B k, c.PreservesCells := by
  induction h with
  | start =>
    refine ⟨0, le_rfl, .ofOpen isOpen_univ, fun V hv _ => ?_⟩
    change IsCell (univ ∩ id ⁻¹' V)
    simpa using hv
  | graph _ hf ih =>
    obtain ⟨k, hk, c, hp⟩ := ih
    exact ⟨k, by omega, c.graphChart hf.1, c.graph_preserves hp hf⟩
  | between _ hl hu _ ih =>
    obtain ⟨k, hk, c, hp⟩ := ih
    exact ⟨k+1, by omega, c.bandChart (fun f hf => (hl f hf).1) (fun g hg => (hu g hg).1),
      c.band_preserves hp _ _⟩

end

end SharpLN.Presentation
