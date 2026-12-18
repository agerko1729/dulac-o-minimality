module

public import SharpLN.RefinedAxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting the elementary axis charts

The same construction with real centers covers the real
counting locus. A logarithmic lift on the retained core
preserves positivity.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open Set Deep Walls

variable {e : Axis} {D : ℝ}

def realAt (e : Axis) (z : ℂ) : Prop := z.im = 0 ∧ (e.isSome → 0 < z.re)

def Map.real : Map D e → Prop
  | .ordinary c _ => c.im = 0
  | .endDisc E c _ => realAt (some E) c
  | .core _ _ => True

def scale (B : ℕ) := AnnularRecursion.margin B / 10

def cost (D B : ℕ) := 1 + 2 * netSize (D + 2) B + (20000 * B) ^ 2

theorem cost_primrec : Primrec₂ cost :=
  (Primrec.nat_add.comp (Primrec.nat_add.comp (.const _) (Primrec.nat_mul.comp (.const _)
    (netSize_primrec.comp (Primrec.nat_add.comp .fst (.const _)) .snd)))
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_mul.comp (.const _) .snd) (.const _))).to₂

theorem scale_eq {B : ℕ} (hB : 2 ≤ B) : scale B = 1 / (1000 * (B : ℝ)) := by
  have hb : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  unfold scale AnnularRecursion.margin
  field_simp
  ring

theorem scale_pos {B : ℕ} (hB : 2 ≤ B) : 0 < scale B := div_pos (AnnularRecursion.margin_pos hB) (by norm_num)

/-- Real centers automatically give real lifts whenever the
target value is real (positive for a logarithmic axis). -/
theorem Map.real_lift (T : Map D e) (ht : T.real) {β : ℝ} (hb : 0 < β) {v : ℂ}
    (hy : realAt e (T.apply β v)) : realAt T.source v := by
  cases T with
  | ordinary c hc =>
    have h := hy.1
    change c.im = 0 at ht
    simp [apply, ht, hb.ne'] at h
    exact ⟨h, by simp [source]⟩
  | endDisc E c hc =>
    have h := hy.1
    have hn := (ht.2 rfl).ne'
    simp [apply, EndChart.map, EndChart.factor, ht.1, hn, hb.ne'] at h
    exact ⟨h, by simp [source]⟩
  | core E he =>
    have h₁ := hy.1
    have h₂ := hy.2 rfl
    simp [apply, factor, -Complex.ofReal_exp] at h₁ h₂
    exact ⟨h₁, fun _ => pos_of_mul_pos_right h₂ (Real.exp_pos _).le⟩

/-- Counting lifts from any specified part of the original
axis. Taking the whole axis or the positive real part gives
separate complex and real covers at the same cost. -/
theorem axis_cover (e : Axis) {B D : ℕ} (hB : 2 ≤ B) (U : Set ℂ) (hU : U ⊆ count e) :
    ∃ S : Finset (Map D e), S.card ≤ cost D B ∧
      ((∀ z ∈ U, realAt e z) → ∀ T ∈ S, T.real) ∧
      ∀ z ∈ U, ∃ T ∈ S, ∃ v ∈ count T.source, T.apply (scale B) v = z := by
  classical
  have hβ := scale_pos hB
  cases e with
  | none =>
    obtain ⟨S, hS, hc⟩ := AnnularCharts.strip_cover hB (A := U) (fun _ hz => (hU hz).1)
    let T : U → Map D none := fun z => .ordinary z.val (hU z.property).1
    have hsize : S.card ≤ (20000 * B) ^ 2 := by
      have he : 20 / (AnnularRecursion.margin B / 10) = 20000 * (B : ℝ) := by
        change 20 / scale B = _
        rw [scale_eq hB, div_div_eq_mul_div, div_one]
        ring
      rw [he] at hS
      exact_mod_cast hS
    refine ⟨S.image T, Finset.card_image_le.trans (by unfold cost; omega), ?_, ?_⟩
    · intro hr _ ht
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
      exact (hr c.val c.property).1
    · intro z hz
      obtain ⟨c, hmem, hw⟩ := hc ⟨z, hz⟩
      let v := (z - c.val) / (scale B : ℂ)
      have hn : (scale B : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      refine ⟨T c, Finset.mem_image_of_mem T hmem, v, ⟨?_, by simp [T, Map.source]⟩, ?_⟩
      · rw [show v = _ / (scale B : ℂ) from rfl, norm_div, Complex.norm_of_nonneg hβ.le, div_le_one hβ]
        exact hw.le
      · change c.val + (scale B : ℂ) * v = _
        rw [show v = _ / (scale B : ℂ) from rfl, mul_div_cancel₀ _ hn]
        ring
  | some E =>
    have he (z : ℂ) (hz : z ∈ U) : z ≠ 0 ∧ -Real.log ‖z‖ ∈ E.range := by
      have hc := hU hz
      obtain ⟨hn, hm⟩ := hc.2 E rfl
      exact ⟨hn, (E.log_closed hn).mpr ⟨hc.1, hm⟩⟩
    obtain ⟨S, hs, hS, hc⟩ := core_or_discs E (L := D + 2) hB U he
    let T : (↑S : Set ℂ) → Map D (some E) := fun z => .endDisc E z.val (hU (hs z.property))
    let J : Finset (Map D (some E)) := if h : long E D then {Map.core E h} else ∅
    have hJ : J.card ≤ 1 := by unfold J; split <;> simp
    let W := S.attach.image T
    have hW : W.card ≤ S.card := Finset.card_image_le.trans_eq Finset.card_attach
    refine ⟨J ∪ W, (Finset.card_union_le _ _).trans (by unfold cost; omega), ?_, ?_⟩
    · intro hr X hX
      rcases Finset.mem_union.mp hX with hj | hw
      · unfold J at hj
        split at hj
        · rw [Finset.mem_singleton] at hj
          subst X; exact trivial
        · simp at hj
      · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
        exact hr z.val (hs z.property)
    · intro z hz
      rcases hc z hz with h | ⟨c, hmem, hw⟩
      · push_cast at h
        have hl := long_of_depth h
        obtain ⟨hn, ho, hi, him⟩ := factor_lift hl (he z hz).1 h
        refine ⟨Map.core E hl, Finset.mem_union_left _ (by simp [J, hl]), z / factor D,
          ⟨ho, ?_⟩, him⟩
        rintro i he
        cases Option.some.inj he
        exact ⟨hn, hi⟩
      · have hn := (he _ (hs hmem)).1
        obtain ⟨hcount, him⟩ := EndChart.lift hn hβ hw.le
        let y : (↑S : Set ℂ) := ⟨c, hmem⟩
        refine ⟨T y, Finset.mem_union_right _ (Finset.mem_image_of_mem T (Finset.mem_attach _ y)),
          _, ⟨hcount, by simp [T, Map.source]⟩, him⟩

end

end SharpLN.Annular.Refinement
