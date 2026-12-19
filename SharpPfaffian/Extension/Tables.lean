module

public import SharpPfaffian.Extension.Sharp
public import SharpLN.StratumCriterion
import all SharpLN.PresentationCosts

@[expose] public section

/-!
# A sharp expansion criterion from compact presentations

In the source estimate and the wall geometry the compact auxiliary
sets may lie outside the expansion. Only tables describing sets
already expressible in the expansion get a new sharp cost.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

variable {L : Assignment} {R : Blocks} {E U V H u v : ℕ → ℕ}

/-- Exact charges to be retained. Input costs may come from an
existing filtration, including its two degree-zero truth values. -/
structure Charges (L : Assignment) (R : Blocks) (U V : ℕ → ℕ) : Prop where
  arity : ∀ n X F D, L n X F D → n ≤ F
  zero : TrivialAtZero L
  atom : ∀ n X F D, L n X F D → 0 < D →
    table compress (sources R) n X (U F) ((D+2)^V F)

/-- Positive-cost expressible tables and the original generators. -/
def Seed (L : Assignment) (R : Blocks) : Assignment :=
  fun n X F D => 0 < D ∧ (L n X F D ∨
    (Expressible L X ∧ table compress (sources R) n X F D))

theorem conservative_seed : Conservative (Seed L R) L := by
  rintro n X F D ⟨_, h | h⟩
  · exact ⟨F, D, Cost.atom h⟩
  · exact h.1

theorem Charges.generator (h : Charges L R U V) :
    ∀ n X F D, L n X F D → Cost (Seed L R) n X F D := by
  intro n X F D hx
  rcases Nat.eq_zero_or_pos D with rfl | hd
  · have hn := h.arity _ _ _ _ hx
    have he : zeros (0 : MvPolynomial (Fin n) ℝ) = univ := by ext; simp [zeros]
    have ht : Cost (Seed L R) n univ F 0 := by
      simpa [he] using (Cost.poly (A := Seed L R) (0 : MvPolynomial (Fin n) ℝ)).enlarge hn le_rfl
    rcases h.zero _ _ _ hx with rfl | rfl
    · simpa using ht.compl
    · exact ht
  · exact Cost.atom ⟨hd, .inl hx⟩

theorem Charges.local_bounds (ch : Charges L R U V)
    (src : SourceEstimate R E) (cov : CoverBounds (sources R) compress U V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    LocalBounds (Seed L R) (table compress (sources R)) (coverFormat U) (coverExponent E V) := by
  have hf (F : ℕ) : F+F ≤ coverFormat U F := Nat.le_add_right _ _
  have hf' (F : ℕ) : U F ≤ coverFormat U F := Nat.le_add_left _ _
  have hp (F D : ℕ) : atomDegree E F D ≤ (D+2)^coverExponent E V F :=
    (atom_degree E F D).trans (Nat.pow_le_pow_right (by omega) (by unfold coverExponent; omega))
  have hd (F D : ℕ) : cylinderDegree D ≤ (D+2)^coverExponent E V F :=
    (cylinder_degree D).trans (Nat.pow_le_pow_right (by omega) (by unfold coverExponent; omega))
  have ha {n k d : ℕ} {X : Set (RealSpace n)} (hx : Seed L R n X k d) :
      table compress (sources R) n X (coverFormat U k) ((d+2)^coverExponent E V k) := by
    obtain ⟨hd, hx | hx⟩ := hx
    · exact table_mono (ch.atom _ _ _ _ hx hd) (hf' _)
        (Nat.pow_le_pow_right (by omega) (by unfold coverExponent; omega))
    · refine table_mono hx.2 (le_trans (by omega) (hf k)) ?_
      have hh := Nat.pow_le_pow_right (by omega : 0 < d+2)
        (show 1 ≤ coverExponent E V k by unfold coverExponent; omega)
      rw [pow_one] at hh
      omega
  constructor
  · rintro n X F D ⟨_, hx | hx⟩
    · exact ch.arity _ _ _ _ hx
    · exact hx.2.1
  · exact fun _ _ _ _ hx => hx.1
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

/-- Selection charges one back-projection. The component estimate
uses the same input presentation. -/
def control (u v U V : ℕ → ℕ) (F : ℕ) :=
  selectionFormat U (finalBudget u v F).1 +
    exponent u v V F + exponent u v (selectionExponent V) F

theorem control_mono (hu : Monotone u) (hv : Monotone v)
    (hU : Monotone U) (hV : Monotone V) : Monotone (control u v U V) := by
  have hq : Monotone (fun F : ℕ => F+1+(F+1)) := fun _ _ hab => by dsimp; omega
  have he : Monotone (selectionExponent V) := fun _ _ hab =>
    Nat.mul_le_mul_left _ (hV (hq hab))
  intro a b hab
  have hf := (finalBudget_mono hu hv hab).1
  exact Nat.add_le_add (Nat.add_le_add (hU (hq hf)) (exponent_mono hu hv hV hab))
    (exponent_mono hu hv he hab)

theorem control_primrec (hu : Primrec u) (hv : Primrec v)
    (hU : Primrec U) (hV : Primrec V) : Primrec (control u v U V) := by
  have hc : Primrec (fun F : ℕ => F+1+(F+1)) := Primrec.nat_add.comp Primrec.succ Primrec.succ
  have hp : Primrec (selectionExponent V) := Primrec.nat_mul.comp (.const _) (hV.comp hc)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp
    ((hU.comp hc).comp (Primrec.fst.comp (finalBudget_primrec hu hv)))
    (exponent_primrec hu hv hV)) (exponent_primrec hu hv hp)

theorem selection (h : LocalBounds (Seed L R) (table compress (sources R)) u v)
    (cov : CoverBounds (sources R) compress U V)
    (hu : Monotone u) (hv : Monotone v) (hU : Monotone U) (hV : Monotone V) :
    Selection (Seed L R) (control u v U V) := by
  refine ⟨control_mono hu hv hU hV, fun _ _ _ _ hx => arity_le h.arity hx, ?_, ?_⟩
  · intro X F D hx
    apply (cov.components (cost_presentation h hx)).trans
    apply Nat.cast_le.mpr
    exact (degree_coord D (finalBudget u v F).2 (V (finalBudget u v F).1)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold control exponent; omega))
  · rintro n X Y F D hx hs ⟨_, _, hy⟩
    have ht := cov.select (cost_presentation h hx) hs
    refine Cost.atom ⟨pow_pos (by omega) _, .inr ⟨conservative_seed.cost hy, ?_⟩⟩
    refine table_mono ht (by unfold control; omega) ?_
    exact (degree_coord D (finalBudget u v F).2 (selectionExponent V (finalBudget u v F).1)).trans
      (Nat.pow_le_pow_right (by omega) (by unfold control exponent; omega))

def cellRate (E U V : ℕ → ℕ) :=
  Arity.total (control (coverFormat U) (coverExponent E V) U V)

theorem cellRate_primrec (he : Primrec E) (hu : Primrec U) (hv : Primrec V) :
    Primrec (cellRate E U V) :=
  Arity.total_primrec (control_primrec (coverFormat_primrec hu) (coverExponent_primrec he hv) hu hv)

/-- The filtration on the expansion retains the cost of each
generator and has sharp cylindrical decomposition. -/
theorem sharp_of_covers (ch : Charges L R U V)
    (src : SourceEstimate R E) (cov : CoverBounds (sources R) compress U V)
    (he : Monotone E) (hu : Monotone U) (hv : Monotone V) :
    Sharp L (Seed L R) (cellRate E U V) := by
  have h := selection (ch.local_bounds src cov he hu hv) cov
    (coverFormat_mono hu) (coverExponent_mono he hv) hu hv
  exact ⟨Arity.total_mono h.mono, h.arity, trivial_cost (fun _ _ _ h => (Nat.lt_irrefl 0 h.1).elim),
    ch.generator, conservative_seed, h.sharp_cells⟩

end SharpLN.Extension
