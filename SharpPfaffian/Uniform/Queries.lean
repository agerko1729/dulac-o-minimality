module

public import SharpPfaffian.Uniform.Format

@[expose] public section

/-!
# Bounding the cost of a quantified table

The syntax recursion has length at most `4*f+1`. Its first
coordinate never uses an exponent. All of its degree queries
and the subsequent selection query fit within `selectFormat`.
-/

namespace SharpLN.Uniform

open LN Filtration Set Presentation Presentation.Arity

set_option autoImplicit false

noncomputable section

variable {U H : ℕ → ℕ} {f i t : ℕ}

/-- If the rate at the last format is at most `t`, the same bound
holds throughout the computation of this presentation. -/
theorem budget_power {u v : ℕ → ℕ} (hv : Monotone v) (ht : v (budget u v f i).1 ≤ t) :
    (budget u v f i).2 + 2 ≤ (t+3)^(i+1) := by
  induction i with
  | zero =>
    have hp := (hv (budget_format_le u v f 0)).trans ht
    change v f + 2 ≤ (t+3)^1
    rw [pow_one]
    omega
  | succ i ih =>
    have hq := (hv (budget_mono_depth u v f (Nat.le_succ i)).1).trans ht
    let a := (budget u v f i).2 + 2
    have ha : 2 ≤ a := by unfold a; omega
    have hp : a*(v (budget u v f i).1 + 1) ≤ a*(t+1) :=
      Nat.mul_le_mul_left a (Nat.succ_le_succ hq)
    change a*(v (budget u v f i).1 + 1) + 2 ≤ (t+3)^((i+1)+1)
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right (t+3) (ih hq))
    change a*(v (budget u v f i).1+1)+2 ≤ a*(t+3)
    have he : a*(t+3) = a*(t+1) + a*2 := by rw [← Nat.mul_add]
    omega

theorem exponent_power {u v E : ℕ → ℕ} (hv : Monotone v)
    (ht : v (finalBudget u v f).1 ≤ t) (he : E (finalBudget u v f).1 ≤ t) :
    exponent u v E f ≤ (t+3)^(4*f+3) := by
  have h : (finalBudget u v f).2+2 ≤ (t+3)^(4*f+2) := budget_power hv ht
  rw [show 4*f+3 = (4*f+2)+1 from rfl, pow_succ]
  exact Nat.mul_le_mul h (by omega)

/-- The source is queried at most at twice the table format.
Selection also reads the cover bound two indices further on. -/
theorem local_cap (hu : Monotone U) (hh : Monotone H) (f : ℕ) :
    let x := tableFormat U f
    let k := selectFormat U f
    let t := cap k (H k)
    localRate U H x ≤ t ∧ commonRate U H x ≤ t ∧ selectionExponent (commonRate U H) x ≤ t := by
  let x := tableFormat U f
  let y := x+1+(x+1)
  let k := common U y
  have hy : x+x ≤ k := (show x+x ≤ y by omega).trans (le_common U y)
  have ha : atomExponent H x ≤ (11*k+13)*(H k+2) :=
    Nat.mul_le_mul (by omega) (Nat.add_le_add_right (hh hy) _)
  have hv : commonRate U H x ≤ H k + rate k (H k) :=
    commonRate_mono hu hh (show x ≤ y by omega)
  change 57 + atomExponent H x + (commonRate U H x + commonRate U H x) ≤ cap k (H k) ∧
    commonRate U H x ≤ cap k (H k) ∧ 120 * (H k + rate k (H k)) ≤ cap k (H k)
  unfold cap
  omega

abbrev selectionRate (U H : ℕ → ℕ) (f : ℕ) := selectRate (selectFormat U f) (H (selectFormat U f))

theorem selectionRate_mono (hu : Monotone U) (hh : Monotone H) : Monotone (selectionRate U H) :=
  fun _ _ h => selectRate_mono (selectFormat_mono hu h) (hh (selectFormat_mono hu h))

theorem exponent_le (hu : Monotone U) (hh : Monotone H) (f : ℕ) :
    (finalBudget (localFormat U) (localRate U H) f).2 ≤ selectionRate U H f ∧
    exponent (localFormat U) (localRate U H) (commonRate U H) f ≤ selectionRate U H f ∧
    exponent (localFormat U) (localRate U H) (selectionExponent (commonRate U H)) f ≤
      selectionRate U H f := by
  let k := selectFormat U f
  have hk : f ≤ k := le_selectFormat U f
  let t := cap k (H k)
  have hv := coverExponent_mono hh (commonRate_mono hu hh)
  have hl := local_cap hu hh f
  dsimp only at hl
  rw [← tableFormat_eq U H] at hl
  have ha : (t+3)^(4*f+3) ≤ selectionRate U H f := power_le (by omega) (by omega)
  have h₁ := (exponent_power hv hl.1 hl.2.1).trans ha
  have h₂ := (exponent_power hv hl.1 hl.2.2).trans ha
  refine ⟨?_,h₁,h₂⟩
  exact (Nat.le_add_right _ 2).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h₁)

theorem selectionRate_le (hu : Monotone U) (hh : Monotone H) (f : ℕ) :
    selectionRate U H f ≤ stageExponent U H f := by
  have hf := select_le_stage hu f
  exact (selectRate_mono hf (hh hf)).trans (by unfold stageExponent stageRate; omega)

end

end SharpLN.Uniform
