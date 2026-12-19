module

public import SharpPfaffian.Pfaffian.Claims

@[expose] public section

/-!
# Original LN presentations in the tower

A rounded format, or just a bound on the infimum over
presentations, gives a joint bound at stage zero. Combine this
family with any bounded family before constructing the filtration.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Pfaffian

open SharpLN.Extension SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Tower


variable {A L : Assignment} {H : ℕ → ℕ}

/-- Include the arity in the comparison parameter so even the
individual LN format convention compares in stage zero. -/
inductive OriginalFamily : Tower.Family where
  | ln {n k : ℕ} {C : LN.Cell n} {δ : ℝ} {f : Space n → ℂ} :
      OriginalCost.AtMost C δ f k → OriginalFamily (n+1) (LN.graph C f) (max k (n+1))

def comparison (k : ℕ) := 2 + k + Individual.bound (k+1)

theorem original_cost {n k : ℕ} {X : Set (RealSpace n)} (hx : OriginalFamily n X k) :
    Cost LNGraphs n X (comparison k) 1 := by
  cases hx with
  | @ln m r B δ f hg =>
    obtain ⟨t, ht, hk⟩ := hg.exists_graph
    let J := max r (m+1)
    have h := ht.individual.graph_budget (show m ≤ J+1 by unfold J; omega)
      (show OriginalCost.charge t δ ≤ J+1 by unfold J; omega)
    exact (Cost.atom (LNGraphs.ln h)).enlarge (by unfold comparison J; omega) le_rfl

theorem original_bounded (hs : Sharp LNGraphs A H) (T : System A) : Bounded T OriginalFamily := by
  have hv : Primrec comparison :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (.const 2) .id) (Individual.bound_primrec.comp .succ)
  refine ⟨comparison, hv, fun _ _ _ hx => ⟨0, Nat.zero_le _, ?_⟩⟩
  exact (T.base 0 (exact_cost hs.generators (original_cost hx))).enlarge le_rfl
    (by unfold comparison; omega)

def together (C D : Tower.Family) : Tower.Family := fun n X k => C n X k ∨ D n X k

theorem together_bounded {T : System A} {C D : Tower.Family} (hc : Bounded T C) (hd : Bounded T D) :
    Bounded T (together C D) := by
  obtain ⟨v, hv, hc⟩ := hc
  obtain ⟨w, hw, hd⟩ := hd
  refine ⟨fun k => v k + w k, Primrec.nat_add.comp hv hw, ?_⟩
  rintro n X k (h | h)
  · obtain ⟨j, hj, hh⟩ := hc n X k h
    have he := Nat.le_add_right (v k) (w k)
    exact ⟨j, hj.trans he, hh.enlarge he he⟩
  · obtain ⟨j, hj, hh⟩ := hd n X k h
    have he := Nat.le_add_left (w k) (v k)
    exact ⟨j, hj.trans he, hh.enlarge he he⟩

theorem original_definable (hl : ∀ n X F D, LNGraphs n X F D → L n X F D)
    {n k : ℕ} {X : Set (RealSpace n)} (h : OriginalFamily n X k) : DefinableIn L X :=
  (SharpPeriods.Language.definable_iff X).mpr
    ⟨_, _, exact_cost (fun _ _ _ _ hx => Cost.atom (hl _ _ _ _ hx)) (original_cost h)⟩


end SharpLN.Pfaffian
