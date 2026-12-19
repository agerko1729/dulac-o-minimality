module

public import SharpLN.RefinementFrame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Primitive-recursive refinement parameters

Keep half the previous log margin. The required mesh ratio
depends only on the desired depth and the inverse margin.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Deep

def mesh (B D : ℕ) := B + D + 2

theorem mesh_primrec : Primrec₂ mesh :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp .fst .snd) (.const _)).to₂

def bound (B D : ℕ) := cost D (mesh B D) ^ B

theorem bound_primrec : Primrec₂ bound :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (cost_primrec.comp .snd
    (mesh_primrec.comp .fst .snd)) .fst).to₂

def size (B : ℕ) := 2 * B + 2

theorem size_primrec : Primrec size := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const _) .id) (.const _)

variable {ι : Type*} [Fintype ι] {B D : ℕ} {h : ℝ}

theorem budget (hd : 1 ≤ D) (hk : Fintype.card ι ≤ B) (hh : 0 < h) (hh' : h ≤ 1)
    (he : Real.exp h ≤ 2) (hb : 1 / h ≤ (B : ℝ)) :
    let β := scale (mesh B D)
    Budget ι D β (Real.exp (h / 2)) (h / 2) (size B) ∧ 8 * β ≤ 1 / (D : ℝ) ∧
      1 / (h / 2) ≤ (size B : ℝ) := by
  let V := mesh B D
  let β := scale V
  have hv : 2 ≤ V := by unfold V mesh; omega
  have hB : (B : ℝ) ≤ V := Nat.cast_le.mpr (by unfold V mesh; omega)
  have hD : (D : ℝ) ≤ V := Nat.cast_le.mpr (by unfold V mesh; omega)
  have hV : 0 < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < β := scale_pos hv
  have hp' : 0 < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : β * (V : ℝ) = 1 / 1000 := by
    unfold β
    rw [scale_eq hv]
    field_simp
  have hscale : 8 * β ≤ 1 / (D : ℝ) := (le_div_iff₀ hp').mpr (by
    linarith [mul_le_mul_of_nonneg_left hD hp.le])
  have hs : β ≤ h / 1000 := by
    have hu := (div_le_iff₀ hh).mp (hb.trans hB)
    have he' : β * ((V : ℝ) * h) = h / 1000 := by rw [← mul_assoc, ht]; ring
    linarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hr := Real.add_one_le_exp (h / 2)
  have hl : Real.exp (h / 2) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans he
  have hg : 1 / (h / 2) ≤ (size B : ℝ) := by
    rw [show 1 / (h / 2) = 2 * (1 / h) by ring, size]
    push_cast
    linarith
  refine ⟨⟨hp', hp, by linarith, by linarith, ?_, by linarith, by linarith, hl,
    (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hg, ?_, ?_, ?_⟩, hscale, hg⟩
  · linarith [mul_le_mul_of_nonneg_right hl hp.le]
  · unfold size; omega
  · unfold size; omega
  · exact hl.trans (by exact_mod_cast (show 2 ≤ size B by unfold size; omega))

variable [DecidableEq ι] {e : ι → Axis}

/-- One family works for *all* nonvanishing outputs at the
given degree and format. Their chains need not coincide. -/
theorem refinement {N f : ℕ} (hh : 0 < h) (hh' : h ≤ 1) (he : Real.exp h ≤ 2)
    (hb : 1 / h ≤ (B : ℝ)) (hB : 2 ≤ B) (hf : 0 < f) (hk : Fintype.card ι ≤ B)
    (hD : D = depthBound B f (slopeBound B N))
    (hc : ∀ k ≤ B, ∀ t, RegularCounts 1 0 (FrameChart.format B k) B t → t ≤ N)
    (V : ι → Set ℂ) (hV : ∀ i, V i ⊆ count (e i)) :
    let β := scale (mesh B D)
    ∃ S : Finset (Box e D), S.card ≤ bound B D ∧
      ((∀ i z, z ∈ V i → realAt (e i) z) → ∀ T ∈ S, ∀ i, (T i).real) ∧
      (∀ z ∈ univ.pi V, ∃ T ∈ S, z ∈ apply T β '' (source T).K 1) ∧
      ∀ T ∈ S, (∃ W : FrameChart (source T) (Real.exp (h / 2))
        ((product e).P (Real.exp h)) (product e).frame (Fintype.card (ι ⊕ ι)) (size B),
        W.map = apply T β) ∧
        (∀ z, Function.Bijective (fderiv ℂ (apply T β) z)) ∧
        (∀ m k, k ≤ B → ∀ (G : Chain (product e) (Real.exp h) m k) (H : Poly ι m),
          H.totalDegree ≤ B → (∀ z ∈ (product e).P (Real.exp h), onGraph H G.val z ≠ 0) →
          ∃ (c : ι → ℤ) (b : ℝ), (∀ i, |c i| ≤ slopeBound B N) ∧
            (∀ i ∉ (source T).euler, c i = 0) ∧
            ∀ z ∈ (source T).P (Real.exp (h / 2)),
              |value G H (apply T β z) - (b + ∑ i, (c i : ℝ) * (-Real.log ‖z i‖))| <
                LN.tolerance f) := by
  have hd : 1 ≤ D := by
    have ht := (depth_estimates B f (slopeBound B N) hf).1
    rw [← hD] at ht
    exact_mod_cast (show (1 : ℝ) ≤ D by linarith)
  have hmesh : 2 ≤ mesh B D := by unfold mesh; omega
  obtain ⟨L, hs, _⟩ := budget hd hk hh hh' he hb
  obtain ⟨S, hS, hr, hcov⟩ := boxes (L := D) hmesh V hV
  have hcount := hS.trans (Nat.pow_le_pow_right (show 0 < cost D (mesh B D) by unfold cost; omega) hk)
  refine ⟨S, hcount, hr, hcov, fun T _ => ?_⟩
  refine ⟨⟨chart T L (Real.exp_lt_exp.mpr (half_lt_self hh)), rfl⟩, regular T L.positive, ?_⟩
  intro m k hk' G H hd' hn
  exact data T G H hh hh' hb (he.trans (by exact_mod_cast hB)) hk' hf hd' hn (hc k hk')
    (congrArg (fun n : ℕ => (n : ℝ)) hD) L.positive hs L.outer L.inner L.log_le L.buffer_le

end

end SharpLN.Annular.Refinement
