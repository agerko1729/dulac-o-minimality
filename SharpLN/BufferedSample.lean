module

public import SharpLN.RayPair
public import SharpLN.ShiftedArea

@[expose] public section

/-!
# A realization of the strip estimates using translated area

If every light *enlarged* band gives clear walls for the original
band, take the sample space to be the depth axis itself. The
measure need not be the actual area. For a pair costing little
translated area, the chamber argument applies directly, without
any short-cut requirement.
-/

namespace SharpLN.Annular

open AnnularRecursion Strips Set Function Filter MeasureTheory Ray

noncomputable section

set_option autoImplicit false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}
  (G : Chain A l m B) (T : Tests ι m d) (i : ι) {q w : ℝ}

def areaBudget (A : Product ι) (B : ℕ) (q : ℝ) : ℝ :=
  (Fintype.card ι + A.euler.card : ℕ) * Real.pi * (1 + 6 * margin B) ^ 2 * q

omit [DecidableEq ι] in
private theorem budget_gap (hB : 2 ≤ B) (hi : i ∈ A.euler) (hq : 1 ≤ q) :
    12 * threshold B q ≤ areaBudget A B q := by
  have hb := margin_pos hB
  have ha : (1 : ℝ) ≤ (Fintype.card ι + A.euler.card : ℕ) := by
    have := Finset.card_pos.mpr ⟨i, hi⟩
    exact_mod_cast (show 1 ≤ Fintype.card ι + A.euler.card by omega)
  have h₁ : threshold B q ≤ margin B ^ 2 := by
    apply div_le_self (sq_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have h₂ : (1 + 6 * margin B)^2 ≤ areaBudget A B q := by
    unfold areaBudget
    calc
      _ ≤ (Fintype.card ι + A.euler.card : ℕ) * Real.pi * (1 + 6 * margin B)^2 :=
        le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le ha (by linarith [Real.one_le_pi_div_two]))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
  nlinarith only [hb, h₁, h₂]

/-- Sufficient area and separation estimates for the sample
used in the annular induction. The endpoint atoms ensure both
buffer intervals are in the range of annular depths. -/
theorem Chain.buffered_sample (hi : i ∈ A.euler) (hp : ∀ j ∈ A.euler, 0 < A.inner j)
    (hw : 0 ≤ w) (hq : 1 ≤ q)
    (hchild : AtMost RegularCounts (2 * Fintype.card ι - 1) (A.euler.card - 1)
      (growth B) (2 * d) w)
    {k : ℕ} (z : Fin k → V ι) (hinj : Injective z) (hz : ∀ j, G.RegularOn T (Strip.R B) (z j))
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hs : ν.real univ ≤ areaBudget A B q)
    (hclear : ∀ u v : ℝ, 0 ≤ u - 1/4 → u + 1 < v → v + 1/4 ≤ width A i B →
      ν.real (Icc (u-1/4) (v+1/4)) ≤ 8 * threshold B q →
      G.ClearWalls T i (cutRadius B v) (cutRadius B u)) :
    CurveSample G i d k q w := by
  let x := fun j => Real.log (outer B) - Real.log ‖z j i‖
  let μ := ShiftedArea.shift ν (threshold B q) (width A i B)
  have hm : Measurable (cutRadius B) := (measurable_const.sub measurable_id).exp
  have hx (j : Fin k) : cutRadius B (x j) = ‖z j i‖ := by
    unfold cutRadius x
    rw [sub_sub_cancel, Real.exp_log (norm_pos_iff.mpr ((hz j).1.2 i hi).1)]
  have ht : depth (outer B) (cutRadius B) = id := by
    funext t
    simp [depth, cutRadius]
  have hε : 0 < threshold B q := by
    have := margin_pos G.format_ge
    unfold threshold
    positivity
  refine .mk x z T μ (cutRadius B) (fun _ => 0) (fun _ => 0) (fun _ => True)
    le_rfl hinj hz hm (fun _ => Real.exp_pos _) hx ?_ ?_ ?_
  · refine (measureReal_mono (subset_univ _)).trans ?_
    change μ.real univ ≤ areaBudget A B q
    rw [show μ.real univ = ν.real univ / 2 + 6 * threshold B q from ShiftedArea.total ν hε.le]
    linarith [budget_gap i G.format_ge hi hq]
  · intro j _ _
    constructor
    · exact integrable_zero _ _ _
    · simp
    · exact integrable_zero _ _ _
    · simp; positivity
    · simp
    · simp
  intro u v hu huv hv _ _ _ _ ha
  rw [ht, preimage_id_eq] at ha
  obtain ⟨hu', hv', hsmall⟩ := ShiftedArea.buffer ν hu hv huv hε ha
  exact G.walls_pair T i hi hp hw hchild x z hinj hz (cutRadius B) hm hx
    (hclear u v hu' huv hv' hsmall)

end

end SharpLN.Annular
