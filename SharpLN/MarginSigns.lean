module

public import SharpLN.DomainMargins
public import SharpLN.GraphMargins
import Mathlib.Tactic.Linarith

/-!
# Polynomial checks for the positive margins

The real fiber tests also recover the squares of the
unscaled radii. Three weak quadratic inequalities per
coordinate impose a specified positive margin.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

variable {n : ℕ} {δ : ℝ} {x : RealSpace n} {t s : ℝ}

inductive Kind where | point | disc | punctured | annulus

def Fiber.kind : Fiber n → Kind
  | .point => .point
  | .disc _ => .disc
  | .punctured _ => .punctured
  | .annulus _ _ => .annulus

def Cell.kind : {n : ℕ} → Cell n → Fin n → Kind
  | _, .nil => Fin.elim0
  | _, .snoc C F => Fin.snoc C.kind F.kind

def cuts {α : Type*} [CommRing α] (k : Kind) (t s O I : α) : Fin 3 → α :=
  let u := t^2 + O - (t+s)^2
  match k with
  | .point => ![1-s, 0, 0]
  | .disc => ![u, t^2 + O - (s-t)^2, 0]
  | .punctured => ![u, t-s, 0]
  | .annulus => ![u, t-s, (t-s)^2 - (t^2-I)]

private theorem all_three {a b c : ℝ} :
    (∀ i, 0 ≤ ![a, b, c] i) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, ?_⟩
  rintro ⟨h₁, h₂, h₃⟩ i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃

private theorem real_sq {z : ℂ} (h : z.im = 0) : (z^2).re = ‖z‖^2 := by
  rw [Complex.sq_norm]
  simp [pow_two, Complex.normSq_apply, h]

private theorem square_le {w r : ℝ} (hr : 0 ≤ r) : w^2 ≤ r^2 ↔ -r ≤ w ∧ w ≤ r := by
  rw [← abs_le, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]

private theorem disc_cuts {r : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    ((t+s)^2 ≤ r^2 ∧ (s-t)^2 ≤ r^2) ↔ s ≤ r - |t| := by
  rw [square_le hr, square_le hr, show (s ≤ r - |t|) = (|t| ≤ r-s) by apply propext; constructor <;> intro h <;> linarith,
    abs_le]
  constructor
  · rintro ⟨⟨_, ht⟩, _, hu⟩
    constructor <;> linarith
  · rintro ⟨ht, hu⟩
    constructor <;> constructor <;> linarith

private theorem lower_cut {r : ℝ} (hr : 0 ≤ r) :
    (0 ≤ t - s ∧ r^2 ≤ (t - s)^2) ↔ s ≤ t - r := by
  constructor
  · rintro ⟨h, he⟩
    have := (sq_le_sq₀ hr h).mp he
    linarith
  · intro h
    have he : r ≤ t-s := by linarith
    exact ⟨hr.trans he, (sq_le_sq₀ hr (hr.trans he)).mpr he⟩

theorem Fiber.cuts_iff (F : Fiber n) (hr : F.realAt (liftReal x)) (hs : 0 < s) (ht : F.positive t) :
    (∀ i, 0 ≤ cuts F.kind t s (F.check (liftReal x) t true).re (F.check (liftReal x) t false).re i) ↔
      s ≤ F.gap x t := by
  have hu (a : ℂ) (h : a.im = 0) : t^2 + (a^2 - (t : ℂ)^2).re = ‖a‖^2 := by
    rw [Complex.sub_re, real_sq h, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  have hl (a : ℂ) (h : a.im = 0) : t^2 - ((t : ℂ)^2 - a^2).re = ‖a‖^2 := by
    rw [Complex.sub_re, real_sq h, ← Complex.ofReal_pow, Complex.ofReal_re]; ring
  cases F with
  | point => simp [kind, gap, cuts, all_three]
  | disc a =>
    change (∀ i, 0 ≤ ![_, _, (0 : ℝ)] i) ↔ _
    rw [all_three]
    simp only [check, ↓reduceIte, hu a hr, sub_nonneg, le_refl, and_true]
    exact disc_cuts (norm_nonneg a) hs
  | punctured a =>
    change (∀ i, 0 ≤ ![_, _, (0 : ℝ)] i) ↔ _
    rw [all_three]
    simp only [check, ↓reduceIte, hu _ hr, sub_nonneg, le_refl, and_true, gap,
      le_min_iff, sq_le_sq₀ (add_pos ht hs).le (norm_nonneg _)]
    rw [le_sub_iff_add_le']
    exact and_comm
  | annulus a b =>
    simp only [kind, gap, cuts, check, ↓reduceIte, Bool.false_eq_true, all_three, hu _ hr.2, hl _ hr.1,
      le_min_iff]
    rw [sub_nonneg, sub_nonneg (a := (t-s)^2), lower_cut (norm_nonneg _),
      sq_le_sq₀ (add_pos ht hs).le (norm_nonneg _), le_sub_iff_add_le' (a := t) (b := s)]
    exact and_comm

def Cell.cut (C : Cell n) (x : RealSpace n) (s : ℝ) (j : Fin n) : Fin 3 → ℝ :=
  cuts (C.kind j) (x j) s (C.check (liftReal x) j true).re (C.check (liftReal x) j false).re

theorem Cell.inside_iff_cuts (C : Cell n) (hp : 0 < δ) (hr : (C.extend δ).real)
    (hx : x ∈ (C.extend δ).realDomain) (hs : 0 < s) :
    C.inside x s ↔ ∀ j i, 0 ≤ C.cut x s j i := by
  induction C with
  | nil => exact iff_of_true trivial (fun j => j.elim0)
  | @snoc m C F ih =>
    have he := ih hr.1 hx.1
    have hh := F.realAt_of_extend hp (hr.2 _ hx.1)
    have hp' : F.pointCondition (x (Fin.last m)) := by
      cases F with
      | point =>
        have ht := hx.2.1
        change (x (Fin.last m) : ℂ) = 0 at ht
        exact_mod_cast ht
      | disc | punctured | annulus => exact trivial
    have ht : F.positive (x (Fin.last m)) := by cases F <;> exact hx.2.2
    have hc := F.cuts_iff hh hs ht
    have hu (j : Fin m) : (C.snoc F).cut x s j.castSucc = C.cut (Fin.init x) s j := by
      simp only [cut, kind, check, Fin.snoc_castSucc]
      rfl
    have hv : (∀ i, 0 ≤ (C.snoc F).cut x s (Fin.last m) i) ↔ s ≤ F.gap (Fin.init x) (x (Fin.last m)) := by
      simp only [cut, kind, check, Fin.snoc_last]
      exact hc
    refine ⟨fun h j => ?_, fun h => ⟨he.mpr ?_, hp', hv.mp (h _)⟩⟩
    · refine Fin.lastCases (hv.mpr h.2.2) (fun i => ?_) j
      rw [hu]
      exact he.mp h.1 i
    · intro i
      rw [← hu]
      exact h _

end

end SharpLN.LN
