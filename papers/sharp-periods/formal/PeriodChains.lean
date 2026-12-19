module

public import PeriodBoxes
public import SharpLN.RealChainCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# From polydisc tuples to bounded LN chains

Chain rules in SharpLN use only chain states. Append the original tuple
to a list of coordinate states, and multiply the ordinary derivative
rules by the extended radius to account for the LN frame.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN.LN MvPolynomial SharpLN.Polynomial

namespace SharpPeriods.Boxes

def price (k : ℕ) := 4 ^ (k + 1) + 4 * k + 6 * k ^ 3

theorem price_mono : Monotone price := by intro a b h; unfold price; gcongr

theorem price_large (k : ℕ) : k + 1 ≤ price k := by
  have : 0 < 4 ^ (k + 1) := by positivity
  unfold price
  omega

variable {n m s k : ℕ}

private theorem budget_mono {C : Cell n} {a b : ℕ} (h : C.budget a) (hab : a ≤ b) : C.budget b := by
  cases C with
  | nil => exact le_trans h hab
  | snoc =>
    obtain ⟨ho, u, v, hu, hv, hh⟩ := h
    exact ⟨ho, u, v, hu, hv, hh.trans hab⟩

namespace Tuple

variable (G : Tuple n m s k)

private def R := min G.radius 2
private def δ := 1 / G.R

private theorem R_large : 1 < G.R := lt_min G.large one_lt_two
private theorem R_bound : G.R ∈ Ioc 0 2 := ⟨zero_lt_one.trans G.R_large, min_le_right _ _⟩

private theorem gap_bound : 1 / (1 - G.δ) ≤ (k : ℝ) + 1 := by
  have he : 1 / (1 - G.δ) = 1 / (G.R - 1) + 1 := by
    unfold δ
    field_simp [G.R_bound.1.ne', (sub_pos.mpr G.R_large).ne']
    ring
  rw [he]
  unfold R
  by_cases h : G.radius ≤ 2
  · rw [min_eq_left h]; linarith [G.gap]
  · rw [min_eq_right (le_of_not_ge h)]
    have : (2 : ℝ) ≤ k := by exact_mod_cast G.level
    linarith

private theorem extension : (box s 1 n).extend G.δ = box s G.R n := by
  simp [box_extend, δ]

private theorem in_disc {z : Space n} (hz : z ∈ ((box s 1 n).extend G.δ).domain) :
    z ∈ polydisc n G.radius := by
  rw [G.extension] at hz
  exact fun i => (box_disc G.R_bound.1 hz i).trans_le (min_le_left _ _)

private def rows (j : Fin n) : Fin (n + m) → MvPolynomial (Fin (n + m)) ℂ :=
  Fin.append
    (fun i => if i = j then (if j.val < s then X (j.castAdd m) else C (G.R : ℂ)) else 0)
    (fun i => if j.val < s then G.rule i j else C (G.R : ℂ) * G.rule i j)

private def chain : Chain ((box s 1 n).extend G.δ) (n + m) where
  value z := Fin.append z (G.value z)
  rule i j := G.rows j i
  supBound := k
  sup_nonneg := Nat.cast_nonneg _
  bounded z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, G.extension] at *
      exact (box_disc G.R_bound.1 hz j).le.trans
        (G.R_bound.2.trans (by exact_mod_cast G.level))
    · rw [Fin.append_right]
      exact G.bounded z (G.in_disc hz) j
  analytic z hz i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ) j).analyticAt z
    · simp only [Fin.append_right]
      exact G.holomorphic z (G.in_disc hz) j
  eqn z hz i j := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [rows, Fin.append_left, G.extension, box_frame]
      by_cases he : a = j
      · subst a
        by_cases h : j.val < s <;> simp [h]
      · simp [he]
    · simp only [rows, Fin.append_right, G.extension, box_frame]
      have he := G.eqn z (G.in_disc hz) b j
      by_cases h : j.val < s
      · simpa [h] using he
      · simp only [h, ↓reduceIte, one_mul] at he
        simp [h, he]

private theorem row_bound (j : Fin n) (i : Fin (n + m)) :
    ((G.rows j i).totalDegree : ℝ) + norm₁ (G.rows j i) ≤ 3 * k := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast G.level
  have hR : ‖(G.R : ℂ)‖ ≤ 2 := by simpa [abs_of_pos G.R_bound.1] using G.R_bound.2
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [rows, Fin.append_left]
    split
    · split
      · simp only [totalDegree_X, Nat.cast_one, norm₁_X]; linarith
      · simp only [totalDegree_C, Nat.cast_zero, norm₁_C]; linarith
    · simp
  · simp only [rows, Fin.append_right]
    have hd : ((G.rule b j).totalDegree : ℝ) ≤ k := Nat.cast_le.mpr (G.degree b j)
    have hn : norm₁ (G.rule b j) ≤ k :=
      (Finset.single_le_sum (fun i _ => norm₁_nonneg (G.rule i j)) (Finset.mem_univ b)).trans
        (G.norm j)
    split
    · linarith
    · have ht : (C (G.R : ℂ) * G.rule b j).totalDegree ≤ k := by
        exact (totalDegree_mul _ _).trans (by simpa using G.degree b j)
      have hu : norm₁ (C (G.R : ℂ) * G.rule b j) ≤ 2 * k := by
        refine (norm₁_mul_le _ _).trans ?_
        rw [norm₁_C]
        exact mul_le_mul hR hn (norm₁_nonneg _) (by norm_num)
      linarith [Nat.cast_le (α := ℝ) |>.mpr ht]

private theorem chain_bound : G.chain.weight ≤ price k := by
  have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr G.arity
  have hm : (m : ℝ) ≤ k := Nat.cast_le.mpr G.length
  have hs : (∑ i, ∑ j, (((G.rows j i).totalDegree : ℝ) + norm₁ (G.rows j i))) ≤
      6 * (k : ℝ) ^ 3 := calc
    _ ≤ ∑ _i : Fin (n + m), ∑ _j : Fin n, (3 * k : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => G.row_bound j i
    _ = (n + m : ℝ) * (n * (3 * k)) := by simp
    _ ≤ (k + k : ℝ) * (k * (3 * k)) := by gcongr
    _ = _ := by ring
  simp only [Chain.weight, chain, price, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  linarith [show (0 : ℝ) ≤ 4 ^ (k + 1) by positivity]

private def family : BoundedChains (box s 1 n) G.δ 1 (price k) where
  pos := one_div_pos.mpr G.R_bound.1
  small := (div_lt_one G.R_bound.1).mpr G.R_large
  ordered := box_ordered s n _
  domainReal := by rw [G.extension]; exact box_real _ _ _
  cost := by
    rw [G.extension]
    apply budget_mono (box_budget s n G.R_bound)
    exact (show 4 ^ (n + 1) ≤ price n by unfold price; omega).trans (price_mono G.arity)
  gap := G.gap_bound.trans (by exact_mod_cast price_large k)
  count := le_trans (by omega) (price_large k)
  size _ := n + m
  G _ := G.chain
  weight _ := G.chain_bound

/-- A uniform price for realizing all outputs on the same extended cell. -/
theorem presentation : ∃ δ : ℝ, ∃ T : BoundedChains (box s 1 n) δ 1 (price k),
    ∃ f : Fin m → Fin T.total, ∀ (z : Space n) i, T.entry (f i) z = G.value z i := by
  let T := G.family
  let f : Fin m → Fin T.total := fun i => Fintype.equivFin T.Entries ⟨0, Fin.natAdd n i⟩
  refine ⟨G.δ, T, f, fun z i => ?_⟩
  unfold BoundedChains.entry f
  rw [Equiv.symm_apply_apply]
  exact Fin.append_right _ _ _

end Tuple

end SharpPeriods.Boxes
