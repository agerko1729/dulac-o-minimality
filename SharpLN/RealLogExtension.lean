module

public import SharpLN.ChartMember
public import SharpLN.LogExtension
import Mathlib.Tactic.Linarith

/-!
# Real images and lifts for variable radii

Logarithmic coordinates lift through real exponentials.
Ordinary coordinates include translated charts at the ends
of long annuli, where small buffers preserve positivity.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Refinement

noncomputable section

open LN.Charts Walls

theorem Map.real_image {D β : ℝ} {e : Axis} (T : Map D e) (ht : T.real)
    (hb : 0 < β) (hβ : β ≤ 1 / 4) {v : ℂ} (hv : ‖v‖ < 2) (hr : realAt T.source v) :
    realAt e (T.apply β v) := by
  cases T with
  | ordinary c hc =>
    change c.im = 0 at ht
    simp [realAt, apply, ht, hr.1]
  | endDisc E c hc =>
    have hl := (abs_lt.mp ((Complex.abs_re_le_norm v).trans_lt hv)).1
    have h₁ : 0 < 1 + β * v.re := by
      linarith [mul_lt_mul_of_pos_left hl hb]
    simp only [realAt]
    constructor
    · simp [apply, EndChart.map, EndChart.factor, ht.1, hr.1]
    · intro _
      simpa [apply, EndChart.map, EndChart.factor, ht.1] using mul_pos (ht.2 rfl) h₁
  | core E he =>
    constructor
    · simp [apply, Deep.factor, -Complex.ofReal_exp, hr.1]
    · intro _
      simp [apply, Deep.factor, -Complex.ofReal_exp, hr.2 rfl, Real.exp_pos]

theorem positive_logs {κ : Type*} {x : κ → ℂ} (hr : ∀ i, (x i).im = 0 ∧ 0 < (x i).re) :
    MonomialChart.positive (MonomialChart.logs x) = x := by
  funext i
  have he : ((x i).re : ℂ) = x i := Complex.ext rfl (hr i).1.symm
  have hn : ‖x i‖ = (x i).re := by
    calc
      _ = ‖((x i).re : ℂ)‖ := congrArg norm he.symm
      _ = _ := Complex.norm_of_nonneg (hr i).2.le
  rw [MonomialChart.positive, MonomialChart.logs, hn, Real.exp_log (hr i).2, he]

theorem radii_pos {n : ℕ} (R : Radii n) (t : ℝ) : R.fiber.positive t ↔ 0 < t := by
  by_cases ha : R.annulus <;> simp [Radii.fiber, LN.Fiber.positive, ha]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → Axis}
  {m p k f B N : ℕ} {δ h : ℝ} {C : LN.Cell m}
  (U : Frame C δ h e p k) (L : Inputs k f B N δ h)
  (T : Box e (required B f N)) (R : Radii m)

theorem piece_real (ht : ∀ i, (T i).real)
    (hu : ∀ x ∈ (product e).P (Real.exp h), realInput e x → C.realPart (U.map x))
    {X : Piece T} (ha : Step.Admissible (refined U L T) X R f)
    {z} (hz : z ∈ (product (newAxes T X)).P (Real.exp (newMargin T h)))
    (hr : realInput (newAxes T X) z) :
    (C.snoc R.fiber).realPart (Step.map (refined U L T) X z) := by
  let w := Mixed.apply X.coords z
  have he : MonomialChart.positive (MonomialChart.logs (Mixed.tail z)) = Mixed.tail z :=
    positive_logs (fun i => ⟨(hr (.inr i)).1, (hr (.inr i)).2 rfl⟩)
  have hw (i) : (w (.inr i)).im = 0 ∧ 0 < (w (.inr i)).re := by
    change (X.coords.map (Mixed.tail z) i).im = 0 ∧ 0 < (X.coords.map (Mixed.tail z) i).re
    rw [← he, MonomialChart.map_positive]
    exact ⟨rfl, Real.exp_pos _⟩
  let E := relabel (axes T)
  let x := E.map (Step.restrict w)
  have hx : realInput (axes T) x := by
    intro i
    obtain ⟨j, rfl⟩ := E.index.surjective i
    rw [show x (E.index j) = Step.restrict w j from E.at_index _ _]
    change realAt (axes T (numbering (axes T) j)) _
    cases j with
    | inl i => rw [left (axes T)]; exact hr (.inl i)
    | inr i => rw [right (axes T)]; exact ⟨(hw (some i)).1, fun _ => (hw (some i)).2⟩
  rw [newSource] at hz
  have hb := (E.buffer _).mpr (ha.into (limits_apply U L T) L.fpos hz).1
  let K := (refineBudget U L).1
  let Y := chart T K (Real.exp_lt_exp.mpr (half_lt_self L.positive))
  have hv : C.realPart (U.map (Y.map x)) :=
    hu _ (Y.into hb) (fun i => (T i).real_image (ht i) K.positive K.small
      ((hb.1 i).trans_le K.buffer_le) (hx i))
  simp only [Step.map, Function.comp_apply, Step.continuation, LN.Cell.realPart,
    Fin.init_snoc, Fin.snoc_last]
  exact ⟨hv, (hw none).1, (radii_pos R _).mpr (hw none).2⟩

theorem piece_lift (D : Labels (rank T) → Piece T)
    (hp : ∀ a x, base (MonomialChart.positive x) ∈ (logarithmic (edges (axes T))).K 1 →
        R.fiber.contains (Step.parameterized (refined U L T) a (base (MonomialChart.positive x)))
          (MonomialChart.positive x none) →
        ∃ i v, MonomialChart.positive v ∈ (D i).domain.product.K 1 ∧
          (D i).coords.map (MonomialChart.positive v) = MonomialChart.positive x)
    {v : ι → ℂ} (hv : v ∈ (product (axes T)).K 1) (hr : realInput (axes T) v)
    {y : ℂ} (hy : R.fiber.contains (U.map (apply T (ratio B f N) v)) y)
    (hy' : y.im = 0 ∧ R.fiber.positive y.re) :
    ∃ i : Labels (rank T), ∃ x ∈ (product (newAxes T (D i))).K 1,
      realInput (newAxes T (D i)) x ∧
      Step.map (refined U L T) (D i) x = Fin.snoc (U.map (apply T (ratio B f N) v)) y := by
  let E := relabel (axes T)
  let z := E.inv v
  have hK := (E.counting (E.inv v)).mp (by rwa [Relabel.map_inv])
  have heq : (refined U L T).map z = U.map (apply T (ratio B f N) v) := by
    rw [refined_eq, E.map_inv]
  have hb := (Mixed.mem_K _ _ z).mp hK
  let u : Step.Param (ordinary (axes T)) (h / 2) :=
    ⟨Mixed.ordinary z, fun i => (hb.1 i).trans_lt (Real.one_lt_exp_iff.mpr (half_pos L.positive))⟩
  let w := Mixed.tail (Step.extend z y)
  have he : MonomialChart.positive (MonomialChart.logs w) = w := by
    apply positive_logs
    rintro (_ | i)
    · exact ⟨hy'.1, (radii_pos R _).mp hy'.2⟩
    · have h := hr (numbering (axes T) (.inr i))
      rw [right (axes T)] at h
      exact ⟨h.1, h.2 rfl⟩
  have hs := hp u (MonomialChart.logs w)
  rw [he] at hs
  have hw : R.fiber.contains (Step.parameterized (refined U L T) u (base w)) (w none) := by
    change R.fiber.contains ((refined U L T).map (Mixed.join (Mixed.ordinary z) (Mixed.tail z))) y
    rwa [Mixed.join_eq, heq]
  obtain ⟨i, t, ht, ht'⟩ := hs hb.2 hw
  refine ⟨i, Mixed.join (Mixed.ordinary z) (MonomialChart.positive t), ?_, ?_, ?_⟩
  · rw [newSource]
    exact (Mixed.mem_K _ _ _).mpr ⟨hb.1, ht⟩
  · rintro (j | j)
    · have h := hr (numbering (axes T) (.inl j))
      rw [left (axes T)] at h
      exact h
    · exact ⟨rfl, fun _ => Real.exp_pos _⟩
  · have hj : Mixed.join (Mixed.ordinary z) w = Step.extend z y := Mixed.join_eq (Step.extend z y)
    simp only [Step.map, Function.comp_apply, Mixed.apply, Mixed.tail_join, Mixed.ordinary_join,
      ht', hj, Step.continuation, Step.restrict_extend, heq]
    rfl

end

end SharpLN.Annular.Refinement
