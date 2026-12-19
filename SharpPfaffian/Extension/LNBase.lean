module

public import SharpPfaffian.Extension.Reduct
public import SharpLN.MainTheorem

@[expose] public section

/-!
# The starting LN structure

Use the released LN-with-exponential theorem and, for the
smaller base, restrict to the language of the real LN graphs.
Each such graph retains its integer format and degree one.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {n : ℕ} {X : Set (RealSpace n)}

theorem shape_of_cell (hx : IsCell X) : CellShape X := by
  induction hx with
  | start => exact .start
  | graph _ hf ih => exact .graph ih hf.1
  | between _ hl hu ho ih =>
    exact .between ih (fun f hf => (hl f hf).1) (fun f hf => (hu f hf).1) ho

private def positive (A : Assignment) : Assignment := fun n X F D => 0 < D ∧ A n X F D

/-- Require positive degree on the auxiliary generators. The cost
rules still supply all zero-degree polynomial and constant tests. -/
theorem lnExp_base : Effective (Atoms 0) := by
  obtain ⟨A, E, U, ha, pe, he, pu, hu, _, hc⟩ := effective_ln_exp
  have hsub : ∀ n X F D, Cost (positive A) n X F D → A n X F D :=
    fun _ _ _ _ hx => ha.closed _ _ _ _ (exact_cost (fun _ _ _ _ hy => Cost.atom hy.2) hx)
  let H := fun F => E F + U F
  refine ⟨positive A, H, Primrec.nat_add.comp pe pu, ?_⟩
  refine ⟨fun _ _ h => Nat.add_le_add (he h) (hu h), fun _ _ _ _ h => ha.arity _ _ _ _ (hsub _ _ _ _ h),
    trivial_cost (fun _ _ _ hy => (Nat.lt_irrefl 0 hy.1).elim), ?_,
    fun _ _ _ _ hx => ha.definable _ _ _ _ hx.2, ?_⟩
  · intro n X F D hx
    exact Cost.atom ⟨by cases hx <;> omega, ha.generators _ _ _ _ hx⟩
  · intro n N F D X hn hx
    obtain ⟨m, hm, P, hp⟩ := hc n N F D X hn (fun i => hsub _ _ _ _ (hx i))
    let C : Partition X m := ⟨P.part, fun i => shape_of_cell (P.cell i), P.connected, P.covers,
      P.separate, P.cylindrical, P.compatible⟩
    have hE : E F ≤ H F := Nat.le_add_right _ _
    refine ⟨m, hm.trans (Nat.pow_le_pow_right (by omega) hE), C, fun i => ?_⟩
    have hi : Cost (positive A) n (P.part i) (U F) ((D+2)^E F) :=
      Cost.atom ⟨pow_pos (by omega) _, hp i⟩
    exact hi.enlarge (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega) hE)

/-- The real LN graph atoms without unrestricted exponential. -/
inductive LNGraphs : Assignment where
  | ln {m k : ℕ} {C : LN.Cell m} {δ : ℝ} {f : Space m → ℂ} :
      GraphBudget C δ f k → LNGraphs (m+1) (graph C f) (max 2 (max k (m+1))) 1

theorem ln_base : Effective LNGraphs := by
  apply lnExp_base.reduct
  intro n X F D hx
  cases hx with
  | ln hh => exact Cost.atom (.ln hh)

end SharpLN.Extension
