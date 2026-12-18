module

public import SharpLN.PolyCurveFibers

/-!
# The remaining hypothesis in Lemma 2.1

For dimensions zero and one the component estimates close the induction
directly. In dimension at least two we still need the quantitative
stratification and Stokes data described in `BoundaryData`.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent

open Set

/-- Exactly the induction step still to be constructed. -/
def HigherBoundaries (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ m q k b η D (p : Piece m k), 2 ≤ k → k ≤ q → 0 < b → b ≤ 1 →
    η ≤ FlagRecursion.threshold k b → Presentation q b η D p →
    ∃ P ≤ (D+2)^(a m q), Nonempty (BoundaryData (factored m q) b η p P)

/-- A threshold and exponent uniform across pieces with fixed
ambient dimensions. Only the threshold depends on the angle. -/
def FactoredFiberBound : Prop :=
  ∃ e : ℕ → ℕ → ℕ, Primrec₂ e ∧
    ∀ m q k b η D (p : Piece m k), k ≤ q → 0 < b → b ≤ 1 →
      η ≤ FlagRecursion.threshold k b → Presentation q b η D p →
      ∀ y, (p.map ⁻¹' {y}).Finite ∧ (p.map ⁻¹' {y}).ncard ≤ (D+2)^e m q

private def score (a : ℕ → ℕ → ℕ) (m q : ℕ) := a m q + (3*m+1)

private theorem score_pr {a : ℕ → ℕ → ℕ} (ha : Primrec₂ a) : Primrec₂ (score a) :=
  Primrec.nat_add.comp₂ ha (Primrec.succ.comp₂ (Primrec.nat_mul.comp₂ (.const 3) .left))

/-- Numerical reduction common to the two versions of the boundary argument. -/
def HigherStep (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ m q k b η D (p : Piece m k), 2 ≤ k → k ≤ q → 0 < b → b ≤ 1 →
    η ≤ FlagRecursion.threshold k b → Presentation q b η D p → p.source.Nonempty →
    ∃ P ≤ (D+2)^(a m q), 1 ≤ P ∧ ∀ V : ℕ,
      (∀ j, 0 < j → j ≤ k → ∀ D' ≤ P, ∀ N',
        Sample (factored m q) (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V) →
      ∀ y, (p.map ⁻¹' {y}).encard ≤ (↑(∑ j ∈ Finset.range k, P^(2*(j+1)) * V) : ℕ∞)

theorem of_higher_step (a : ℕ → ℕ → ℕ) (ha : Primrec₂ a)
    (step : HigherStep a) : FactoredFiberBound := by
  refine ⟨FlagRecursion.uniformExponent (score a),
    FlagRecursion.uniformExponent_primrec (score_pr ha), ?_⟩
  intro m q k b η D f hk hb hb1 hη hf y
  apply encard_le_coe_iff_finite_ncard_le.mp
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  apply Nat.cast_le.mpr
  -- Include one in the zeroth layer. This makes every child
  -- majorant positive, even when the original piece is empty.
  let R (i : ℕ) (b η : ℝ) (d N : ℕ) :=
    Sample (factored m q) i b η d N ∨ (i = 0 ∧ N = 1)
  have small (d : ℕ) : (d+2)^(3*m+1) ≤ (d+2)^(score a m q) :=
    Nat.pow_le_pow_right (by omega) (by unfold score; omega)
  refine FlagRecursion.angular_count_le R (score a) m q ?_ ?_ hk hb hb1 hη
    (Or.inl ⟨f, ⟨hf⟩, y, hn⟩)
  · rintro b η d N _ _ _ (⟨p, ⟨hp⟩, z, hz⟩ | ⟨_, rfl⟩)
    · exact (Nat.cast_le.mp (hz.trans (encard_le_card.trans hp.zero_bound))).trans (small d)
    · exact Nat.one_le_pow _ _ (by omega)
  · rintro i b η d N hpos hi hb hb' he (⟨p, ⟨hp⟩, z, hz⟩ | ⟨hzero, _⟩)
    swap
    · omega
    have hlt := (he.trans (FlagRecursion.threshold_le_half _ hb.le)).trans_lt (half_lt_self hb)
    by_cases h : i = 1
    · subst i
      let P := (d+2)^(3*m+1)
      have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have hc : N ≤ P := Nat.cast_le.mp (hz.trans (hp.one_bound hlt z))
      refine ⟨P, small d, fun V hV => ?_⟩
      have hv := hV 1 (by decide) le_rfl 0 (Nat.zero_le _) 1 (Or.inr ⟨rfl, rfl⟩)
      have hs : 0 < P^2 * V := Nat.mul_pos (pow_pos hP 2) hv
      simpa using hc.trans (Nat.le_mul_of_pos_right _ hs)
    · by_cases hne : p.source.Nonempty
      swap
      · have hem : p.map ⁻¹' {z} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x _ => hne ⟨x, x.prop⟩
        rw [hem, encard_empty] at hz
        have : N = 0 := by simpa using hz
        exact ⟨0, Nat.zero_le _, fun _ _ => this.symm ▸ Nat.zero_le _⟩
      obtain ⟨P, hP, hP', hstep⟩ := step m q i b η d p (by omega) hi hb hb' he hp hne
      have ha' : a m q ≤ score a m q := by unfold score; omega
      refine ⟨P, hP.trans (Nat.pow_le_pow_right (by omega) ha'), fun V hV => ?_⟩
      have hc := hstep V (fun j hj hjk d' hd N' hs => hV j hj hjk d' hd N' (Or.inl hs)) z
      exact (Nat.cast_le.mp (hz.trans hc)).trans (Nat.le_mul_of_pos_left _ hP')

theorem of_higher_boundaries (a : ℕ → ℕ → ℕ) (ha : Primrec₂ a)
    (boundary : HigherBoundaries a) : FactoredFiberBound := by
  apply of_higher_step a ha
  intro m q k b η d p h₂ hk hb hb' he hp _
  obtain ⟨P, hP, ⟨B⟩⟩ := boundary m q k b η d p h₂ hk hb hb' he hp
  have hlt := (he.trans (FlagRecursion.threshold_le_half _ hb.le)).trans_lt (half_lt_self hb)
  exact ⟨P, hP, (Nat.succ_le_of_lt (Fin.pos B.start)).trans B.hnum,
    fun _ hv y => boundary_bound B (hp.openMap hlt) hv y⟩

end SharpLN.FiberDescent
