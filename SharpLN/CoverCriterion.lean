module

public import SharpLN.CompressCosts
public import SharpLN.TableProjection

@[expose] public section

/-!
# Compact cover criterion for the component axiom (§§8–9)

Three geometric inputs remain: a component estimate for independent
blocks on polynomial supports, partitions of families of compact
limits, and presentations of the LN generators. The exponential
generator needs only to be present among the blocks. The conclusion
applies to expressions with all Boolean and coordinate operations.
-/

namespace SharpLN.Presentation

open LN Filtration Set

set_option autoImplicit false

noncomputable section

variable {R : Blocks} {E U V : ℕ → ℕ}

def coverFormat (U : ℕ → ℕ) (F : ℕ) := F+F + U F

def coverExponent (E V : ℕ → ℕ) (F : ℕ) := 57 + atomExponent E F + (V F + V F)

theorem coverFormat_primrec (hu : Primrec U) : Primrec (coverFormat U) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp .id .id) hu

theorem coverExponent_primrec (he : Primrec E) (hv : Primrec V) : Primrec (coverExponent E V) :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (.const 57) (atomExponent_primrec he))
    (Primrec.nat_add.comp hv hv)

theorem coverFormat_mono (hu : Monotone U) : Monotone (coverFormat U) :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add h h) (hu h)

theorem coverExponent_mono (he : Monotone E) (hv : Monotone V) : Monotone (coverExponent E V) :=
  fun _ _ h => Nat.add_le_add (Nat.add_le_add_left (atomExponent_mono he h) _)
    (Nat.add_le_add (hv h) (hv h))

/-- Only LN atoms, with their original norm and extension budgets. -/
def GraphTables (R : Blocks) (U V : ℕ → ℕ) : Prop :=
  ∀ n (C : Cell n) δ f k, GraphBudget C δ f k →
    table compress (sources R) (n+1) (graph C f) (U (max 2 k)) (3^V (max 2 k))

theorem table_local (src : SourceEstimate R E)
    (cov : CoverBounds (sources R) compress U V) (hln : GraphTables R U V)
    (hex : R 2 univ expGraph 2 1) (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    LocalBounds (Atoms 0) (table compress (sources R)) (coverFormat U) (coverExponent E V) := by
  have hf (F : ℕ) : F+F ≤ coverFormat U F := Nat.le_add_right _ _
  have hf' (F : ℕ) : U F ≤ coverFormat U F := Nat.le_add_left _ _
  have hp (F D : ℕ) : atomDegree E F D ≤ (D+2)^coverExponent E V F :=
    (atom_degree E F D).trans (Nat.pow_le_pow_right (by omega) (by unfold coverExponent; omega))
  have hd (F D : ℕ) : cylinderDegree D ≤ (D+2)^coverExponent E V F :=
    (cylinder_degree D).trans (Nat.pow_le_pow_right (by omega) (by unfold coverExponent; omega))
  have ha {n k d : ℕ} {X : Set (RealSpace n)} (hx : Atoms 0 n X k d) :
      table compress (sources R) n X (coverFormat U k) ((d+2)^coverExponent E V k) := by
    cases hx with
    | @ln n k C δ f hx =>
      rw [max_eq_left (arity_le_graph_budget hx)]
      exact table_mono (hln n C δ f k hx) (hf' _) (Nat.pow_le_pow_right (by omega)
        (by unfold coverExponent; omega))
    | exp => exact table_mono (src.exp hex) (hf 2) (hp 2 1)
  constructor
  · intro n X F D h
    cases h <;> omega
  · intro n X F D h
    cases h <;> omega
  · exact table_mono
  · intro n X F D k d hx hk hd
    exact table_mono (ha hx) (coverFormat_mono hu hk)
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hd 2) _).trans
        (Nat.pow_le_pow_right (by omega) (coverExponent_mono he hv hk)))
  · intro n F D p hn hD
    exact table_mono (src.poly p hn hD) (hf F) (hp F D)
  · intro n X F D l hn hdep hX
    refine table_mono (table_boolean l hn hdep hX) (le_trans (by omega) (hf F)) ?_
    have hh := Nat.pow_le_pow_right (by omega : 0 < l.length*D+2)
      (show 1 ≤ coverExponent E V F by unfold coverExponent; omega)
    rw [pow_one] at hh
    omega
  · intro n m X Y F D hn hm hc hX
    cases hc with
    | first => exact table_mono (table_first hX hm) (hf F) (hd F D)
    | last => exact table_mono (table_last hX hm) (hf F) (hd F D)
    | project =>
      exact table_mono (cov.projection hX) (hf' F) (Nat.pow_le_pow_right (by omega)
        (by unfold coverExponent; omega))

/-- A reduction, conditional on the stated source, cover and
generator estimates. No effective statement on quantified
sets is assumed. -/
theorem lnExp_of_compact_covers (src : SourceEstimate R E)
    (cov : CoverBounds (sources R) compress U V) (hln : GraphTables R U V)
    (hex : R 2 univ expGraph 2 1)
    (pe : Primrec E) (pu : Primrec U) (pv : Primrec V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    LNExpBound :=
  transfer (table_local src cov hln hex he hu hv)
    (coverFormat_primrec pu) (coverExponent_primrec pe pv)
    (coverFormat_mono hu) (coverExponent_mono he hv) (cov.transfer pv hv)

end

end SharpLN.Presentation
