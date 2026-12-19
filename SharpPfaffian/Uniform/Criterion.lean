module

public import SharpPfaffian.Uniform.Covers
public import SharpPfaffian.Uniform.Cells
public import SharpPfaffian.Uniform.Queries
import all SharpLN.PresentationCosts

@[expose] public section

/-!
# The sharp expansion criterion with an independent format

The exponent may be any monotone function. Covers, quantified
tables, and the individual cells all use the same query format.
The filtration keeps the original generators at their exact costs.
Only expressible tables are added to these generators.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity
open Extension (Charges Seed Sharp Effective CellEstimate conservative_seed trivial_cost grow_covers)

set_option autoImplicit false

noncomputable section

variable {L : Assignment} {R : Blocks} {U H : ℕ → ℕ}

theorem common_covers (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (hu : Monotone U) (hh : Monotone H) :
    CoverBounds (sources R) compress (common U) (commonRate U H) := by
  have ht (f) : CompactInduction.coverTotal U f ≤ common U f := Nat.le_add_left _ _
  refine grow_covers (covers_of_primitive_walls src walls hu hh) ht fun f => ?_
  exact (rate_mono (ht f) (hh (ht f))).trans (Nat.le_add_left _ _)

theorem common_charges (ch : Charges L R U H) (hh : Monotone H) :
    Charges L R (common U) (commonRate U H) :=
  ch.grow (fun f => by unfold common; omega)
    (fun f => (hh (le_common U f)).trans (Nat.le_add_right _ _))

/-- The compact table of a cost derivation. This statement applies
in every arity and includes quantified input. -/
theorem table_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (ch : Charges L R U H) (hu : Monotone U) (hh : Monotone H)
    {n F D : ℕ} {X : Set (RealSpace n)} (hx : Cost (Seed L R) n X F D) :
    table compress (sources R) n X (stageFormat U F) ((D+2)^stageExponent U H F) := by
  have cov := common_covers src walls hu hh
  have hl := (common_charges ch hh).local_bounds src cov hh (common_mono hu) (commonRate_mono hu hh)
  have hm : (finalBudget (localFormat U) (localRate U H) F).1 ≤ stageFormat U F := by
    rw [tableFormat_eq]
    exact (table_le_select U F).trans (select_le_stage hu F)
  have he := (exponent_le hu hh F).1.trans (selectionRate_le hu hh F)
  exact table_mono (cost_presentation hl hx) hm (power_le (by omega) he)

theorem covers_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (hu : Monotone U) (hh : Monotone H) :
    CoverBounds (sources R) compress (stageFormat U) (stageExponent U H) := by
  have hq (f) : common U f ≤ stageFormat U f :=
    (common_le_select hu f).trans (select_le_stage hu f)
  refine grow_covers (common_covers src walls hu hh) hq fun f => ?_
  have he := rate_mono (hq f) (hh (hq f))
  have hg := hh (hq f)
  unfold commonRate stageExponent stageRate
  omega

theorem selection_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (ch : Charges L R U H) (hu : Monotone U) (hh : Monotone H) :
    Selection (Seed L R) (selectFormat U) (selectionRate U H) := by
  have cov := common_covers src walls hu hh
  have hl := (common_charges ch hh).local_bounds src cov hh (common_mono hu) (commonRate_mono hu hh)
  refine ⟨selectFormat_mono hu, selectionRate_mono hu hh,
    fun _ _ _ _ hx => arity_le hl.arity hx, ?_, ?_⟩
  · intro X F D hx
    apply (cov.components (cost_presentation hl hx)).trans
    apply Nat.cast_le.mpr
    exact (degree_coord D _ _).trans (power_le (by omega) (exponent_le hu hh F).2.1)
  · rintro n X Y F D hx hs ⟨_, _, hy⟩
    have ht := cov.select (cost_presentation hl hx) hs
    have hf : selectionFormat (common U) (finalBudget (localFormat U) (localRate U H) F).1 =
        selectFormat U F := by rw [tableFormat_eq]; rfl
    refine Cost.atom ⟨pow_pos (by omega) _, .inr ⟨conservative_seed.cost hy, ?_⟩⟩
    refine table_mono ht hf.le ?_
    exact (degree_coord D _ _).trans (power_le (by omega) (exponent_le hu hh F).2.2)

theorem grow_cells {A : Assignment} {e u e' u' : ℕ → ℕ} (hc : CellEstimate (Cost A) e u)
    (he : ∀ f, e f ≤ e' f) (hu : ∀ f, u f ≤ u' f) : CellEstimate (Cost A) e' u' := by
  intro n N F D X hN hX
  obtain ⟨m,hm,P,hP⟩ := hc n N F D X hN hX
  exact ⟨m,hm.trans (power_le (by omega) (he F)),P,
    fun i => (hP i).enlarge (hu F) (power_le (by omega) (he F))⟩

/-- Both the cell formats and the arguments to the source exponent
are independent of that exponent. -/
theorem cells_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (ch : Charges L R U H) (hu : Monotone U) (hh : Monotone H) :
    CellEstimate (Cost (Seed L R)) (stageExponent U H) (stageFormat U) := by
  have ctrl := selection_of_walls src walls ch hu hh
  have hf (F) : total (selectFormat U) F ≤ stageFormat U F := le_selectFormat U _
  refine grow_cells ctrl.sharp_cells ?_ hf
  intro F
  let k := stageFormat U F
  change rate (total (selectFormat U) F) (selectRate k (H k)) ≤ stageRate k (H k)
  exact (rate_mono (hf F) le_rfl).trans (Nat.le_add_left _ _)

/-- The ordinary sharp package, after all format-dependent steps
are complete. -/
theorem sharp_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (ch : Charges L R U H) (hu : Monotone U) (hh : Monotone H) :
    Sharp L (Seed L R) (stageExponent U H) :=
  ⟨stageExponent_mono hu hh, (selection_of_walls src walls ch hu hh).arity,
    trivial_cost (fun _ _ _ h => (Nat.lt_irrefl 0 h.1).elim), ch.generator, conservative_seed,
    grow_cells (cells_of_walls src walls ch hu hh) (fun _ => le_rfl) (fun _ => le_stageRate _ _)⟩

theorem effective_of_walls (src : SourceEstimate R H) (walls : PrimitiveWalls R U H)
    (ch : Charges L R U H) (pu : Primrec U) (ph : Primrec H)
    (hu : Monotone U) (hh : Monotone H) : Effective L :=
  ⟨_,_,stageExponent_primrec pu ph, sharp_of_walls src walls ch hu hh⟩

end

end SharpLN.Uniform
