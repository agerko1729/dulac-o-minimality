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

theorem of_higher_boundaries (a : ℕ → ℕ → ℕ) (ha : Primrec₂ a)
    (boundary : HigherBoundaries a) : FactoredFiberBound := by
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
    · obtain ⟨P, hP, ⟨B⟩⟩ := boundary m q i b η d p (by omega) hi hb hb' he hp
      have ha' : a m q ≤ score a m q := by unfold score; omega
      refine ⟨P, hP.trans (Nat.pow_le_pow_right (by omega) ha'), fun V hV => ?_⟩
      have hc := boundary_bound B (hp.openMap hlt)
        (fun j hj hjk d' hd N' hs => hV j hj hjk d' hd N' (Or.inl hs)) z
      have hP' : 1 ≤ P := Nat.le_trans (Nat.succ_le_of_lt (Fin.pos B.start)) B.hnum
      exact (Nat.cast_le.mp (hz.trans hc)).trans (Nat.le_mul_of_pos_left _ hP')

end SharpLN.FiberDescent
