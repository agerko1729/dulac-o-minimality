module

public import SharpLN.LogNoetherian
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The tuples of §2.1 of the period paper

The first `s` variables have Euler derivatives and range over `(0,1)`.
The others have ordinary derivatives and range over `(-1,1)`. The extension
is holomorphic even at the missing axes. For each differentiation
variable we sum the coefficient norms over all entries of its rule.
-/

set_option autoImplicit false

noncomputable section

open Set SharpLN.LN

namespace SharpPeriods.Boxes

def realBox (n s : ℕ) : Set (RealSpace n) :=
  {x | ∀ j, x j ∈ Ioo (if j.val < s then 0 else -1) 1}

def polydisc (n : ℕ) (r : ℝ) : Set (Space n) := {z | ∀ j, ‖z j‖ < r}

/-- A tuple with an admissible level. The rule variables are the
arguments followed by the chain entries. -/
structure Tuple (n m s k : ℕ) where
  arity : n ≤ k
  length : m ≤ k
  euler : s ≤ n
  level : 2 ≤ k
  radius : ℝ
  large : 1 < radius
  gap : 1 / (radius - 1) ≤ k
  value : Space n → Space m
  holomorphic : ∀ z ∈ polydisc n radius, ∀ i, AnalyticAt ℂ (fun w => value w i) z
  bounded : ∀ z ∈ polydisc n radius, ∀ i, ‖value z i‖ ≤ k
  real : ∀ x ∈ realBox n s, ∀ i, (value (liftReal x) i).im = 0
  rule : Fin m → Fin n → MvPolynomial (Fin (n + m)) ℂ
  degree : ∀ i j, (rule i j).totalDegree ≤ k
  norm : ∀ j, ∑ i, SharpLN.Polynomial.norm₁ (rule i j) ≤ k
  eqn : ∀ z ∈ polydisc n radius, ∀ i j,
    (if j.val < s then z j else 1) * deriv (fun t => value (Function.update z j t) i) (z j) =
      MvPolynomial.eval (Fin.append z (value z)) (rule i j)

variable {n m s k : ℕ}

def Tuple.graph (G : Tuple n m s k) : Set (RealSpace (n + m)) :=
  {x | (fun j => x (j.castAdd m)) ∈ realBox n s ∧ ∀ i,
    x (Fin.natAdd n i) = (G.value (liftReal (fun j => x (j.castAdd m))) i).re}

/-- Use the punctured LN disc on Euler axes. -/
def box (s : ℕ) (r : ℝ) : (n : ℕ) → Cell n
  | 0 => .nil
  | n + 1 => (box s r n).snoc (if n < s then .punctured (fun _ => r) else .disc r)

theorem box_extend (s n : ℕ) (δ : ℝ) : (box s 1 n).extend δ = box s (1 / δ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < s <;> simp [box, Cell.extend, ih, Fiber.extend, h]

theorem box_ordered (s n : ℕ) (δ : ℝ) : (box s 1 n).orderedOnExtension δ := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    by_cases h : n < s <;> simp [box, Cell.orderedOnExtension, Fiber.orderedAt, h, ih]

theorem box_real (s n : ℕ) (r : ℝ) : (box s r n).real := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    by_cases h : n < s <;> simp [box, Cell.real, Fiber.realAt, h, ih]

theorem box_realDomain (s n : ℕ) : (box s 1 n).realDomain = realBox n s := by
  induction n with
  | zero => ext; simp [box, Cell.realDomain, realBox]
  | succ n ih =>
    ext x
    have he : x ∈ realBox (n + 1) s ↔ Fin.init x ∈ realBox n s ∧
        x (Fin.last n) ∈ Ioo (if n < s then 0 else -1) 1 := by
      constructor
      · exact fun h => ⟨fun i => h i.castSucc, h (Fin.last n)⟩
      · rintro ⟨h,k⟩ i
        exact Fin.lastCases k (fun j => h j) i
    rw [he]
    by_cases h : n < s
    · simp [box, Cell.realDomain, ih, Fiber.contains, Fiber.positive, h, abs_lt]
      grind
    · simp [box, Cell.realDomain, ih, Fiber.contains, Fiber.positive, h, abs_lt]

theorem box_disc {r : ℝ} (hr : 0 < r) : (box s r n).domain ⊆ polydisc n r := by
  induction n with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro z hz
    have hl : ‖z (Fin.last n)‖ < r := by
      by_cases h : n < s
      · simp only [box, h, ↓reduceIte, Cell.domain, mem_ofPred_eq, Fiber.contains] at hz
        simpa [abs_of_pos hr] using hz.2.2
      · simp only [box, h, ↓reduceIte, Cell.domain, mem_ofPred_eq, Fiber.contains] at hz
        simpa [abs_of_pos hr] using hz.2
    exact fun i => Fin.lastCases hl (fun j => ih hz.1 j) i

theorem box_frame (s : ℕ) (r : ℝ) (z : Space n) (j : Fin n) :
    (box s r n).frame z j = if j.val < s then z j else (r : ℂ) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) j
    · by_cases h : n < s <;> simp [box, Cell.frame, Fiber.weight, h]
    · simp only [box, Cell.frame, Fin.snoc_castSucc, ih, Fin.val_castSucc, Fin.init]

private def emptyChain (C : Cell n) : Chain C 0 where
  value _ := 0
  rule i := i.elim0
  supBound := 0
  sup_nonneg := le_rfl
  bounded _ _ i := i.elim0
  analytic _ _ i := i.elim0
  eqn _ _ i := i.elim0

private theorem radius_budget (C : Cell n) (c : ℕ) (r : ℝ) (hr : r ∈ Ioc 0 2) :
    FunctionBudget C c (fun _ => r) (c + n + 2) := by
  unfold FunctionBudget
  split
  · intro z hz
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    push_cast
    linarith [hr.2]
  · refine ⟨0, emptyChain C, MvPolynomial.C r, by simp, ?_⟩
    simp [emptyChain, Chain.weight, abs_of_pos hr.1]
    linarith [hr.2]

/-- Recursively charge even the constant radii in the extended LN cell. -/
theorem box_budget (s n : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 2) :
    (box s r n).budget (4 ^ (n + 1)) := by
  induction n with
  | zero => simp [box, Cell.budget]
  | succ n ih =>
    have hn := length_lt_cell_budget ih
    refine ⟨?_, 4 ^ (n + 1), 4 ^ (n + 1) + n + 2, ih, ?_, ?_⟩
    · intro z _
      by_cases h : n < s <;> simp [Fiber.orderedAt, h, hr.1.ne']
    · split <;> exact radius_budget _ _ r hr
    · rw [pow_succ 4 (n + 1)]
      have : 4 ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ n + 1 by omega)
      omega

end SharpPeriods.Boxes
