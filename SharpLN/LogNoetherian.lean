module

public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import SharpLN.PolynomialNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Original log-Noetherian data

G. Binyamini, *Log-Noetherian functions*, arXiv:2405.16963v1,
Definitions 5 and 8, (16)–(22), §6. We work with presentation
bounds so that there is no need to compute a minimum.

A radius is supplied as a function on tuples. Only its values on
the appropriate prefix enter the definitions. In an extension the
same function supplies the continuation of the unscaled radius.
A chain uses analytic representatives in ambient coordinates. At
point fibers the standard derivative is zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

open Finset

abbrev Space (n : ℕ) := Fin n → ℂ
abbrev RealSpace (n : ℕ) := Fin n → ℝ

def liftReal {n : ℕ} (x : RealSpace n) : Space n := fun i => x i

/-- The radius of an ordinary disc must be constant. -/
inductive Fiber (n : ℕ) where
  | point
  | disc (r : ℂ)
  | punctured (r : Space n → ℂ)
  | annulus (inner outer : Space n → ℂ)

inductive Cell : ℕ → Type where
  | nil : Cell 0
  | snoc {n : ℕ} (C : Cell n) (F : Fiber n) : Cell (n+1)

variable {n : ℕ}

def Fiber.contains (F : Fiber n) (z : Space n) (t : ℂ) : Prop :=
  match F with
  | .point => t = 0
  | .disc r => ‖t‖ < ‖r‖
  | .punctured r => t ≠ 0 ∧ ‖t‖ < ‖r z‖
  | .annulus l r => ‖l z‖ < ‖t‖ ∧ ‖t‖ < ‖r z‖

def Cell.domain : {n : ℕ} → Cell n → Set (Space n)
  | _, .nil => Set.univ
  | _, .snoc C F => {z | Fin.init z ∈ C.domain ∧ F.contains (Fin.init z) (z (Fin.last _))}

def Fiber.positive (F : Fiber n) (t : ℝ) : Prop :=
  match F with
  | .point | .disc _ => True
  | .punctured _ | .annulus _ _ => 0 < t

/-- Section 2.5 keeps both sides of an ordinary real disc. -/
def Cell.realDomain : {n : ℕ} → Cell n → Set (RealSpace n)
  | _, .nil => Set.univ
  | _, .snoc C F => {x | Fin.init x ∈ C.realDomain ∧
      F.contains (liftReal (Fin.init x)) (x (Fin.last _)) ∧ F.positive (x (Fin.last _))}

def Fiber.realAt (F : Fiber n) (z : Space n) : Prop :=
  match F with
  | .point => True
  | .disc r => r.im = 0
  | .punctured r => (r z).im = 0
  | .annulus l r => (l z).im = 0 ∧ (r z).im = 0

def Cell.real : {n : ℕ} → Cell n → Prop
  | _, .nil => True
  | _, .snoc C F => C.real ∧ ∀ x ∈ C.realDomain, F.realAt (liftReal x)

def Fiber.weight (F : Fiber n) (t : ℂ) : ℂ :=
  match F with
  | .point => 0
  | .disc r => r
  | .punctured _ | .annulus _ _ => t

def Cell.frame : {n : ℕ} → Cell n → Space n → Space n
  | _, .nil, _ => Fin.elim0
  | _, .snoc C F, z => Fin.snoc (C.frame (Fin.init z)) (F.weight (z (Fin.last _)))

noncomputable def Fiber.extend (F : Fiber n) (δ : ℝ) : Fiber n :=
  match F with
  | .point => .point
  | .disc r => .disc (r / δ)
  | .punctured r => .punctured (fun x => r x / δ)
  | .annulus l r => .annulus (fun x => (δ : ℂ) * l x) (fun x => r x / δ)

noncomputable def Cell.extend : {n : ℕ} → Cell n → ℝ → Cell n
  | _, .nil, _ => .nil
  | _, .snoc C F, δ => .snoc (C.extend δ) (F.extend δ)

def Fiber.orderedAt (F : Fiber n) (z : Space n) : Prop :=
  match F with
  | .point => True
  | .disc r => r ≠ 0
  | .punctured r => r z ≠ 0
  | .annulus l r => 0 < ‖l z‖ ∧ ‖l z‖ < ‖r z‖

/-- Definition 8 requires the *unscaled* radii to stay ordered on
the enlarged base. -/
def Cell.orderedOnExtension : {n : ℕ} → Cell n → ℝ → Prop
  | _, .nil, _ => True
  | _, .snoc C F, δ =>
    C.orderedOnExtension δ ∧ ∀ z ∈ (C.extend δ).domain, F.orderedAt z

theorem real_mem_domain (C : Cell n) {x : RealSpace n} (hx : x ∈ C.realDomain) :
    liftReal x ∈ C.domain := by
  induction C with
  | nil => exact Set.mem_univ _
  | snoc C F ih =>
    exact ⟨ih hx.1, hx.2.1⟩

theorem Fiber.contains_extend (F : Fiber n) {z : Space n} {t : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (h : F.contains z t) : (F.extend δ).contains z t := by
  have hout (r : ℂ) : ‖r‖ ≤ ‖r / (δ : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, le_div_iff₀ hδ]
    exact mul_le_of_le_one_right (norm_nonneg _) hδ'
  have hin (r : ℂ) : ‖(δ : ℂ) * r‖ ≤ ‖r‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_le_of_le_one_left (norm_nonneg _) hδ'
  cases F with
  | point => exact h
  | disc r => exact lt_of_lt_of_le h (hout r)
  | punctured r => exact ⟨h.1, h.2.trans_le (hout _)⟩
  | annulus l r => exact ⟨(hin _).trans_lt h.1, h.2.trans_le (hout _)⟩

theorem Cell.domain_subset_extend (C : Cell n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    C.domain ⊆ (C.extend δ).domain := by
  induction C with
  | nil => exact Set.Subset.rfl
  | snoc C F ih =>
    intro z hz
    exact ⟨ih hz.1, F.contains_extend hδ hδ' hz.2⟩

theorem Cell.realDomain_subset_extend (C : Cell n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    C.realDomain ⊆ (C.extend δ).realDomain := by
  induction C with
  | nil => exact Set.Subset.rfl
  | snoc C F ih =>
    intro z hz
    refine ⟨ih hz.1, F.contains_extend hδ hδ' hz.2.1, ?_⟩
    cases F <;> exact hz.2.2

open SharpLN.Polynomial (norm₁ norm₁_nonneg)

/-- An analytic chain with its derivative polynomials and a common
supremum bound. The polynomial arguments are just the chain states. -/
structure Chain (C : Cell n) (N : ℕ) where
  value : Space n → Space N
  rule : Fin N → Fin n → MvPolynomial (Fin N) ℂ
  supBound : ℝ
  sup_nonneg : 0 ≤ supBound
  bounded : ∀ z ∈ C.domain, ∀ i, ‖value z i‖ ≤ supBound
  analytic : ∀ z ∈ C.domain, ∀ i, AnalyticAt ℂ (fun x => value x i) z
  eqn : ∀ z ∈ C.domain, ∀ i j,
    C.frame z j * deriv (fun t => value (Function.update z j t) i) (z j) =
      MvPolynomial.eval (value z) (rule i j)

/-- The chain contribution to (19), excluding the cell cost. -/
noncomputable def Chain.weight {C : Cell n} {N : ℕ} (G : Chain C N) : ℝ :=
  (n : ℝ) + (N : ℝ) +
    (∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j))) + G.supBound

theorem Chain.length_le_weight {C : Cell n} {N : ℕ} (G : Chain C N) :
    (n : ℝ) + N ≤ G.weight := by
  have h : 0 ≤ ∑ i, ∑ j, ((G.rule i j).totalDegree + norm₁ (G.rule i j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (Nat.cast_nonneg _) (norm₁_nonneg _)
  unfold weight
  linarith [G.sup_nonneg]

/-- A function presentation within integer budget `k`, with the
cell cost supplied separately as `c`. The singleton convention at
length zero charges only the constant's modulus. -/
def FunctionBudget (C : Cell n) (c : ℕ) (f : Space n → ℂ) (k : ℕ) : Prop :=
  if n = 0 then ∀ z ∈ C.domain, ‖f z‖ ≤ k
  else ∃ (N : ℕ) (G : Chain C N) (P : MvPolynomial (Fin N) ℂ),
    (∀ z ∈ C.domain, f z = MvPolynomial.eval (G.value z) P) ∧
    (c : ℝ) + G.weight + (P.totalDegree : ℝ) + norm₁ P ≤ k

def Fiber.budget (F : Fiber n) (C : Cell n) (c k : ℕ) : Prop :=
  match F with
  | .point => True
  | .disc r => FunctionBudget C c (fun _ => r) k
  | .punctured r => FunctionBudget C c r k
  | .annulus l r => ∃ i j : ℕ, FunctionBudget C c l i ∧ FunctionBudget C c r j ∧ i+j ≤ k

/-- Recursion (18). The budget charges all radius presentations. -/
def Cell.budget : {n : ℕ} → Cell n → ℕ → Prop
  | _, .nil, k => 1 ≤ k
  | _, .snoc C F, k =>
    (∀ z ∈ C.domain, F.orderedAt z) ∧
    ∃ c u : ℕ, C.budget c ∧ F.budget C c u ∧ 1+c+u ≤ k

theorem length_lt_cell_budget {C : Cell n} {k : ℕ} (h : C.budget k) : n < k := by
  induction C generalizing k with
  | nil => exact h
  | snoc B F ih =>
    obtain ⟨_, c, u, hc, _, hcost⟩ := h
    have := ih hc
    omega

theorem length_le_function_budget {C : Cell n} {c k : ℕ} {f : Space n → ℂ}
    (h : FunctionBudget C c f k) : n ≤ k := by
  by_cases hn : n = 0
  · simp [hn]
  rw [FunctionBudget, ite_eq_right hn] at h
  obtain ⟨N, G, P, _, hcost⟩ := h
  have hh : (n : ℝ) ≤ k := by
    linarith [G.length_le_weight, norm₁_nonneg P, Nat.cast_nonneg (α := ℝ) N,
      Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) P.totalDegree]
  exact Nat.cast_le.mp hh

/-- A real graph generator. The equation uses complex equality to
exclude nonreal values. The domain is exactly the original real cell. -/
def graph (C : Cell n) (f : Space n → ℂ) : Set (RealSpace (n+1)) :=
  {x | Fin.init x ∈ C.realDomain ∧ f (liftReal (Fin.init x)) = (x (Fin.last n) : ℂ)}

/-- Upper bound on the graph format in §6. The factor `1/δ` and
annular modulus are absent as separate costs. The cell and function
are charged on the extension. -/
def GraphBudget (C : Cell n) (δ : ℝ) (f : Space n → ℂ) (k : ℕ) : Prop :=
  0 < δ ∧ δ < 1 ∧ C.orderedOnExtension δ ∧ (C.extend δ).real ∧
  (∀ x ∈ (C.extend δ).realDomain, (f (liftReal x)).im = 0) ∧
  ∃ c t : ℕ, (C.extend δ).budget c ∧ FunctionBudget (C.extend δ) c f t ∧
    (t : ℝ) + 1 / (1 - δ) ≤ k

theorem arity_le_graph_budget {C : Cell n} {δ : ℝ} {f : Space n → ℂ} {k : ℕ}
    (h : GraphBudget C δ f k) : n + 1 ≤ k := by
  obtain ⟨_, hd, _, _, _, c, t, _, hf, hk⟩ := h
  have hnt := length_le_function_budget hf
  have htk : (t : ℝ) < k := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hk
  have ht : t < k := Nat.cast_lt.mp htk
  omega

end SharpLN.LN
