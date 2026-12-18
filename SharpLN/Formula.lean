module

public import SharpLN.FormulaCopy
public import SharpLN.FormulaSigns

@[expose] public section

/-!
# Sharp costs of quantified formulas (Corollary 1.3)

A predicate may be used on arbitrary coordinates and real constants.
Its degree charge before copying is `1+d`, with `d=0` for graphs.
Each binder introduces a last coordinate in its own scope. The cost
bound uses the maximum context length and sums degrees over occurrences.
-/

namespace SharpLN.Formula

open LN Filtration Set

set_option autoImplicit false

noncomputable section

/-- Formulas indexed by the number of variables in their ordered context. -/
inductive Expr : ℕ → Type
  | pred {n a : ℕ} (X : Set (RealSpace a)) (σ : Fin a → Arg n) (d : ℕ) : Expr n
  | zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Expr n
  | pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Expr n
  | neg {n : ℕ} (p : Expr n) : Expr n
  | both {n : ℕ} (p q : Expr n) : Expr n
  | either {n : ℕ} (p q : Expr n) : Expr n
  | ex {n : ℕ} (p : Expr (n+1)) : Expr n
  | all {n : ℕ} (p : Expr (n+1)) : Expr n

namespace Expr

variable {n : ℕ}

/-- Satisfaction set in the free coordinates. -/
def meaning : {n : ℕ} → Expr n → Set (RealSpace n)
  | _, .pred X σ _ => args σ ⁻¹' X
  | _, .zero p => zeros p
  | _, .pos p => {x | 0 < MvPolynomial.eval x p}
  | _, .neg p => (meaning p)ᶜ
  | _, .both p q => meaning p ∩ meaning q
  | _, .either p q => meaning p ∪ meaning q
  | _, .ex p => existsLast (meaning p)
  | _, .all p => forallLast (meaning p)

/-- Number of free variables plus the maximum number of enclosing binders. -/
def context : {n : ℕ} → Expr n → ℕ
  | n, .pred .. | n, .zero .. | n, .pos .. => n
  | _, .neg p => context p
  | _, .both p q | _, .either p q => max (context p) (context q)
  | _, .ex p | _, .all p => context p

/-- Sum of `3+d` per predicate use and `r+2` per polynomial literal of degree `r`. -/
def degree : {n : ℕ} → Expr n → ℕ
  | _, .pred _ _ d => 3+d
  | _, .zero p | _, .pos p => p.totalDegree+2
  | _, .neg p => degree p
  | _, .both p q | _, .either p q => degree p + degree q
  | _, .ex p | _, .all p => degree p

/-- The only input-cost requirement is on predicate occurrences.
No boundedness of the coefficients in a polynomial literal is required. -/
def Admitted (A : Assignment) (K : ℕ) : {n : ℕ} → Expr n → Prop
  | _, @pred _ a X _ d => a ≤ K ∧ Cost A a X K (1+d)
  | _, .zero .. | _, .pos .. => True
  | _, .neg p => Admitted A K p
  | _, .both p q | _, .either p q => Admitted A K p ∧ Admitted A K q
  | _, .ex p | _, .all p => Admitted A K p

/-- Syntactic part of Corollary 1.3 with both quantifiers. -/
theorem cost {A : Assignment} {K v : ℕ} (p : Expr n)
    (h : Admitted A K p) (hv : p.context ≤ v) :
    Cost A n p.meaning (K+v+1) p.degree := by
  induction p with
  | @pred n a X σ d =>
    change n ≤ v at hv
    change Cost A n (args σ ⁻¹' X) (K+v+1) (3+d)
    exact (pullback h.2 h.1 σ).enlarge (by omega) (by omega)
  | @zero n p =>
    change n ≤ v at hv
    exact (Cost.poly p).enlarge (by omega) (Nat.le_add_right _ _)
  | @pos n p =>
    change n ≤ v at hv
    exact (positive_cost p).enlarge (by omega) le_rfl
  | neg _ ih => exact (ih h hv).compl
  | both p q ih₁ ih₂ =>
    have hp := ih₁ h.1 ((le_max_left p.context q.context).trans hv)
    have hq := ih₂ h.2 ((le_max_right p.context q.context).trans hv)
    exact (hp.inter hq).enlarge (max_le le_rfl le_rfl) le_rfl
  | either p q ih₁ ih₂ =>
    have hp := ih₁ h.1 ((le_max_left p.context q.context).trans hv)
    have hq := ih₂ h.2 ((le_max_right p.context q.context).trans hv)
    exact (hp.union hq).enlarge (max_le le_rfl le_rfl) le_rfl
  | ex _ ih => exact existsLast_cost (ih h hv)
  | all _ ih => exact forallLast_cost (ih h hv)

theorem admits_exp (σ : Fin 2 → Arg n) {K : ℕ} (hK : 2 ≤ K) :
    Admitted (Atoms 0) K (.pred expGraph σ 0) :=
  ⟨hK, (Cost.atom Atoms.exp).enlarge hK le_rfl⟩

theorem admits_ln {m k K : ℕ} {C : Cell m} {δ : ℝ} {f : Space m → ℂ}
    (h : GraphBudget C δ f k) (σ : Fin (m+1) → Arg n)
    (hK : 2 ≤ K) (hk : k ≤ K) (ha : m+1 ≤ K) :
    Admitted (Atoms 0) K (.pred (graph C f) σ 0) :=
  ⟨ha, (Cost.atom (Atoms.ln h)).enlarge (max_le hK (max_le hk ha)) le_rfl⟩

/-- Quantified component bounds conditional on the analytic and geometric
component assertion. The exponent works simultaneously for all formulas. -/
theorem component_bound (hbound : LNExpBound) :
    ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
      ∀ n K v (p : Expr n), Admitted (Atoms 0) K p → p.context ≤ v →
        b₀ p.meaning ≤ ↑((p.degree + 2)^E (K+v+1) : ℕ) := by
  obtain ⟨E, hE, hmono, hb⟩ := hbound
  exact ⟨E, hE, hmono, fun n K v p hp hv => hb n _ _ _ (cost p hp hv)⟩

end Expr

end

end SharpLN.Formula
