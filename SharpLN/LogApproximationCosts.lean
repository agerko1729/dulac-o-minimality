module

public import SharpLN.LogApproximation
public import SharpLN.NormalizationCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Costs for approximating a nonvanishing radius

The slope bound is an integer computed from the ordinary
one-dimensional regular count and the product data. Disc
mesh size and required depth are polynomial in these
integers and the original graph format.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Deep

noncomputable section

open Set

def slopeBound (B N : ℕ) := 4096 * B * (N + 1)
def depthBound (B f M : ℕ) := 131072 * (B + 1) * (f + 1) * (M + 1)

theorem slopeBound_primrec : Primrec₂ slopeBound :=
  (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const _) .fst) (Primrec.succ.comp .snd)).to₂

theorem depthBound_primrec : Primrec (fun x : (ℕ × ℕ) × ℕ => depthBound x.1.1 x.1.2 x.2) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const _) (Primrec.succ.comp (Primrec.fst.comp .fst)))
    (Primrec.succ.comp (Primrec.snd.comp .fst))) (Primrec.succ.comp .snd)

theorem depth_estimates (B f M : ℕ) (hf : 0 < f) :
    let D : ℝ := depthBound B f M
    64 < D ∧ 512 * (M : ℝ) / D ^ 2 < 1 / 2 ∧
      B * max (2048 * (M : ℝ) / D) (1 / D * M) < LN.tolerance f := by
  let D : ℝ := depthBound B f M
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hf' : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have he : D = 131072 * (B + 1 : ℝ) * (f + 1 : ℝ) * (M + 1 : ℝ) := by
    unfold D depthBound; push_cast; rfl
  have hp : 131072 * ((M : ℝ) + 1) ≤ D := by
    rw [he]
    calc
      _ = 131072 * 1 * 1 * ((M : ℝ) + 1) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hd : 64 < D := by linarith
  have hd' : 0 < D := by linarith
  have hd'' : D ≤ D ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right hd'.le (by linarith)
  have hh : 65536 * (B : ℝ) * f * M < D := by
    rw [he]
    calc
      _ ≤ 65536 * (B + 1 : ℝ) * (f + 1 : ℝ) * (M + 1 : ℝ) := by gcongr <;> linarith
      _ < _ := by gcongr; norm_num
  have hx : 1 / D * (M : ℝ) ≤ 2048 * (M : ℝ) / D := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hd'.le
  refine ⟨hd, (div_lt_iff₀ (show 0 < D ^ 2 by positivity)).mpr (by linarith), ?_⟩
  change (B : ℝ) * max (2048 * (M : ℝ) / D) (1 / D * M) < LN.tolerance f
  rw [max_eq_left hx, ← mul_div_assoc, LN.tolerance, div_lt_div_iff₀ hd' (by positivity)]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Product ι} {h : ℝ}
  {m B k d N f : ℕ} (G : Chain A (Real.exp h) m k) (H : Poly ι m)

/-- The log approximation required on a refined box follows
from an ordinary regular count. The geometric conditions on
the box are common to all outputs. -/
theorem of_counts (hh : 0 < h) (h₁ : h ≤ 1) (hg : 1 / h ≤ (B : ℝ))
    (he : Real.exp h ≤ B) (hk : k ≤ B) (hf : 0 < f)
    (hd : H.totalDegree ≤ d) (hn : ∀ z ∈ A.P (Real.exp h), onGraph H G.val z ≠ 0)
    (hb : ∀ t, RegularCounts 1 0 (FrameChart.format B k) d t → t ≤ N)
    (U : ι → Set ℂ) (hU : univ.pi U ⊆ A.P (Real.exp (h / 2))) (S : Finset ι) (hs : S ⊆ A.euler)
    (hdeep : ∀ i ∈ S, ∃ e : Walls.Edge, A.inner i = e.inner ∧
      ∀ w ∈ U i, (depthBound B f (slopeBound B N) : ℝ) ≤ DeepLog.depth e (-Real.log ‖w‖))
    (hdisc : ∀ i ∉ S, Small A i (U i) (1 / (depthBound B f (slopeBound B N) : ℝ))) :
    ∃ (a : ι → ℤ) (b : ℝ), (∀ i, |a i| ≤ slopeBound B N) ∧ (∀ i ∉ S, a i = 0) ∧
      ∀ z ∈ univ.pi U, |value G H z - (b + ∑ i, (a i : ℝ) * (-Real.log ‖z i‖))| <
        LN.tolerance f := by
  let R := Real.exp (h / 2)
  let M := slopeBound B N
  let D : ℝ := depthBound B f M
  obtain ⟨hD, hsmall, ht⟩ := depth_estimates B f M hf
  have hdp : 0 < D := lt_trans (by norm_num) hD
  have hR : 1 < R := Real.one_lt_exp_iff.mpr (half_pos hh)
  have hl : R < Real.exp h := Real.exp_lt_exp.mpr (half_lt_self hh)
  have ht' := G.dim_le.trans hk
  have hbound (i) (z) (hz : z ∈ A.P R) : ‖A.D i (onGraph H G.val) z / onGraph H G.val z‖ ≤ M := by
    let b : LocalDisc.Budget A z h B := ⟨hh, h₁, hg, he, ht', G.format_ge.trans hk, hz⟩
    simpa [M, slopeBound] using LocalDisc.logarithmic i b G H hd hn hb
  obtain ⟨a, b, ha, hs', hval⟩ := approximation G H hR hl
    (fun z hz => hn z (A.K_subset_P hl (A.P_subset_K _ hz))) hbound
    hD (Nat.cast_nonneg M) hsmall (show 0 ≤ 1 / D by positivity) hU S hs hdeep hdisc
  refine ⟨a, b, fun i => ?_, hs', fun z hz => (hval z hz).trans_lt ?_⟩
  · exact_mod_cast ha i
  · refine lt_of_le_of_lt ?_ ht
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht')
      (le_max_of_le_left (show 0 ≤ 2048 * (M : ℝ) / D by positivity))

end

end SharpLN.Annular.Deep
