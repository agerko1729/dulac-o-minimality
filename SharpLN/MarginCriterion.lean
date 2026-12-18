module

public import SharpLN.GraphMargins
public import SharpLN.OpenBlocks
public import SharpLN.VerticalCriterion

@[expose] public section

/-!
# A compact criterion using the actual LN and exponential predicates

For LN graphs adjoin a free positive variable limited by the
strict inequalities defining all the fibers of the real cell.
This makes the lifted relation relatively closed in a polynomial
half-space. The source estimate below must apply to these
margin inequalities in addition to ordinary graph intersections.
It is a geometric hypothesis, not a consequence of graph
continuity. The cover and vertical partition bounds are also
separate hypotheses in positive dimensions.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {E U V e u : ℕ → ℕ}

/-- Independent factors allowed in the margin criterion. -/
inductive MarginBlocks : Blocks where
  | ln {n k : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ} :
      GraphBudget C δ f k → MarginBlocks (n+1+1) {y | 0 < y (Fin.last _)}
        (marginGraph C f) (max 2 k + 1) 1
  | exp : MarginBlocks 2 univ expGraph 2 1

/-- Every block product used in the criterion is closed relative
to its ambient predicate. No extension to the edges of an LN
cell is imposed. -/
theorem margin_product_closed {n b f d : ℕ} {W H : Set (RealSpace n)}
    (h : BlockProduct MarginBlocks n W H b f d) :
    ∃ K : Set (RealSpace n), IsClosed K ∧ H = W ∩ K := by
  induction h with
  | free => exact ⟨univ, isClosed_univ, (inter_univ _).symm⟩
  | block h =>
    cases h with
    | ln h => exact ⟨_, isClosed_closure, h.margin_closed⟩
    | exp =>
      exact ⟨expGraph, isClosed_eq (continuous_apply 1)
        (Real.continuous_exp.comp (continuous_apply 0)), (univ_inter _).symm⟩
  | prod _ _ ih ih' =>
    obtain ⟨K, hK, he⟩ := ih
    obtain ⟨L, hL, he'⟩ := ih'
    refine ⟨joinSet K L, (hK.preimage (continuous_project _)).inter
      (hL.preimage (continuous_project _)), ?_⟩
    rw [he, he']
    exact Set.ext fun _ => and_and_and_comm

/-- The source hypothesis only concerns compact sets. -/
theorem margin_source_compact {n F D : ℕ} {X : Set (RealSpace n)}
    (h : sources MarginBlocks n X F D) : IsCompact X := by
  obtain ⟨_, W, H, b, f, d, c, S, hp, _, _, _, _, hW, _, rfl⟩ := h
  obtain ⟨K, hK, he⟩ := margin_product_closed hp
  rw [he, ← inter_assoc, inter_eq_left.mpr hW]
  exact S.isCompact.inter_right hK

private theorem last_levels (n : ℕ) : LevelCosts (fun y : RealSpace (n+1) => y (Fin.last n)) 2 := by
  simpa using levels_polynomial (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n+1)) ℝ)

/-- Format and exponent include the cost of removing the last
coordinate after imposing the margin inequalities. -/
def marginFormat (U : ℕ → ℕ) (F : ℕ) := U (F+1+(F+1))

def marginExponent (E V : ℕ → ℕ) (F : ℕ) :=
  (2 * atomExponent E (F+1) + 2) * (V (F+1+(F+1)) + V (F+1+(F+1)))

theorem marginFormat_primrec (hu : Primrec U) : Primrec (marginFormat U) :=
  hu.comp (Primrec.nat_add.comp Primrec.succ Primrec.succ)

theorem marginExponent_primrec (he : Primrec E) (hv : Primrec V) : Primrec (marginExponent E V) :=
  Primrec.nat_mul.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (.const 2) ((atomExponent_primrec he).comp Primrec.succ)) (.const 2))
    (Primrec.nat_add.comp (marginFormat_primrec hv) (marginFormat_primrec hv))

theorem marginFormat_mono (hu : Monotone U) : Monotone (marginFormat U) :=
  fun _ _ h => hu (by omega)

theorem marginExponent_mono (he : Monotone E) (hv : Monotone V) : Monotone (marginExponent E V) := by
  intro F G h
  have hv' := marginFormat_mono hv h
  exact Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (atomExponent_mono he (Nat.succ_le_succ h))) 2)
    (Nat.add_le_add hv' hv')

private theorem degree_margin (F : ℕ) :
    2 * atomDegree E F 3 + 2 ≤ 3^(2*atomExponent E F+2) := by
  have h := atom_degree E F 3
  let k := atomExponent E F
  have ha : atomDegree E F 3 ≤ 3^(2*k) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left (by decide : 3+2 ≤ 3^2) _)
  have hb : 1 ≤ 3^(2*k) := Nat.one_le_pow _ _ (by decide)
  change 2*atomDegree E F 3+2 ≤ 3^(2*k+2)
  rw [pow_add, show 3^2 = 9 by decide]
  omega

/-- At the original LN budgets, one projection of a margin
predicate gives the exact real graph. -/
theorem margin_tables (src : SourceEstimate MarginBlocks E)
    (cov : CoverBounds (sources MarginBlocks) compress U V) :
    GraphTables MarginBlocks (marginFormat U) (marginExponent E V) := by
  intro n C δ f k h
  let F := max 2 k
  have hn : n+1 ≤ F := (arity_le_graph_budget h).trans (le_max_right _ _)
  have ht := src.open_block (last_levels (n+1)) (Nat.succ_le_succ hn) (by omega)
    (MarginBlocks.ln h) h.margin_closed
  have hc := cov.projection ht
  rw [margin_project] at hc
  refine table_mono hc le_rfl ?_
  unfold marginExponent
  rw [pow_mul]
  exact Nat.pow_le_pow_left (degree_margin (F+1)) _

/-- Enlarging the two geometric majorants preserves the cover
hypothesis. -/
theorem CoverBounds.enlarge {A : Assignment} {g : ℝ → ℝ} (h : CoverBounds A g U V)
    (hU : ∀ F, U F ≤ u F) (hV : ∀ F, V F ≤ e F) : CoverBounds A g u e := by
  intro n F D hn s hs ht
  obtain ⟨m, hm, ⟨P⟩⟩ := h n F D hn s hs ht
  have he := Nat.pow_le_pow_right (by omega : 0 < D+2) (hV F)
  exact ⟨m, hm.trans he, ⟨⟨P.part, P.covers, P.preconnected, P.compatible,
    fun i => table_mono (P.bases i) (hU F) he⟩⟩⟩

private theorem margin_covers {A : Assignment} {g : ℝ → ℝ} (h : CoverBounds A g U V)
    (hu : Monotone U) (hv : Monotone V) :
    CoverBounds A g (marginFormat U) (marginExponent E V) := by
  refine h.enlarge (fun _ => hu (by omega)) ?_
  intro F
  have hh : V F ≤ V (F+1+(F+1)) := hv (by omega)
  exact hh.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))

/-- Sufficient source and compact cover estimates for the
all-dimensions component bound on arbitrary quantified sets. -/
theorem lnExp_of_margin_covers (src : SourceEstimate MarginBlocks E)
    (cov : CoverBounds (sources MarginBlocks) compress U V)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) : LNExpBound :=
  lnExp_of_compact_covers src (margin_covers cov hu hv) (margin_tables src cov) MarginBlocks.exp
    pe (marginFormat_primrec pu) (marginExponent_primrec pe pv)
    he (marginFormat_mono hu) (marginExponent_mono he hv)

/-- The effective filtration, including full cylindrical refinement
and individually bounded definable cells, follows from three
geometric estimates with primitive recursive monotone majorants. -/
theorem effective_of_margin_partitions (src : SourceEstimate MarginBlocks E)
    (cov : CoverBounds (sources MarginBlocks) compress U V)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V)
    (pE : Primrec e) (pU : Primrec u) (hE : Monotone e) (hU : Monotone u)
    (hc : VerticalBounds (definableTable MarginBlocks) e u) : EffectiveLNExp :=
  effective_of_vertical_tables src (margin_covers cov hu hv) (margin_tables src cov) MarginBlocks.exp
    pe (marginFormat_primrec pu) (marginExponent_primrec pe pv)
    he (marginFormat_mono hu) (marginExponent_mono he hv) pE pU hE hU hc

end

end SharpLN.Presentation
