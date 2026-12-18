module

public import SharpLN.LogNoetherian
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Sharp operations and the exponential reduction

The rules are the sharp operations of Binyamini–Novikov–Zak
(arXiv:2209.10972v2, Definition 1.9). This file proves the cost
comparison for changing generators, including the one-unit shift
in Theorem 1.2. It also specifies the remaining component estimate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Filtration

open LN Set

/-- A predicate `A n X F D` assigns a pair to an actual subset of
real coordinate space. Pairs need not be unique. -/
abbrev Assignment := (n : ℕ) → Set (RealSpace n) → ℕ → ℕ → Prop

def zeros {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (RealSpace n) :=
  {x | MvPolynomial.eval x p = 0}

/-- The least family closed under enlargement and the sharp rules.
Projection deletes the last variable. Only cylinders add to format. -/
inductive Cost (A : Assignment) : Assignment where
  | atom {n F D : ℕ} {X : Set (RealSpace n)} : A n X F D → Cost A n X F D
  | poly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Cost A n (zeros p) n p.totalDegree
  | enlarge {n F F' D D' : ℕ} {X : Set (RealSpace n)} :
      Cost A n X F D → F ≤ F' → D ≤ D' → Cost A n X F' D'
  | compl {n F D : ℕ} {X : Set (RealSpace n)} : Cost A n X F D → Cost A n Xᶜ F D
  | project {n F D : ℕ} {X : Set (RealSpace (n+1))} :
      Cost A (n+1) X F D → Cost A n (Fin.init '' X) F D
  | first {n F D : ℕ} {X : Set (RealSpace n)} :
      Cost A n X F D → Cost A (n+1) (Fin.tail ⁻¹' X) (F+1) D
  | last {n F D : ℕ} {X : Set (RealSpace n)} :
      Cost A n X F D → Cost A (n+1) (Fin.init ⁻¹' X) (F+1) D
  | union {n F₁ F₂ D₁ D₂ : ℕ} {X Y : Set (RealSpace n)} :
      Cost A n X F₁ D₁ → Cost A n Y F₂ D₂ →
      Cost A n (X ∪ Y) (max F₁ F₂) (D₁ + D₂)
  | inter {n F₁ F₂ D₁ D₂ : ℕ} {X Y : Set (RealSpace n)} :
      Cost A n X F₁ D₁ → Cost A n Y F₂ D₂ →
      Cost A n (X ∩ Y) (max F₁ F₂) (D₁ + D₂)

theorem arity_le {A : Assignment} (hA : ∀ n X F D, A n X F D → n ≤ F)
    {n F D : ℕ} {X : Set (RealSpace n)} (h : Cost A n X F D) : n ≤ F := by
  induction h with
  | atom h => exact hA _ _ _ _ h
  | poly => exact le_rfl
  | enlarge _ _ _ ih => omega
  | compl _ ih => exact ih
  | project _ ih => omega
  | first _ ih => omega
  | last _ ih => omega
  | union _ _ ih _ => exact le_max_of_le_left ih
  | inter _ _ ih _ => exact le_max_of_le_left ih

/-- Trading a format increment and degree multiplier at each
generator costs that increment and multiplier just once for the
entire expression. There is no dependence on the depth. -/
theorem change_generators {A B : Assignment} (u v : ℕ → ℕ)
    (hu : Monotone u) (hv : Monotone v) (hp : ∀ f, 1 ≤ v f)
    (hatom : ∀ n X F D, A n X F D → Cost B n X (F + u F) (v F * D))
    {n F D : ℕ} {X : Set (RealSpace n)} (h : Cost A n X F D) :
    Cost B n X (F + u F) (v F * D) := by
  have hfmt {a b : ℕ} (hle : a ≤ b) : a + u a ≤ b + u b :=
    Nat.add_le_add hle (hu hle)
  have hcyl (a : ℕ) : a + u a + 1 ≤ a + 1 + u (a+1) := by
    have := hu (Nat.le_add_right a 1)
    omega
  have hsum (a b x y : ℕ) : v a * x + v b * y ≤ v (max a b) * (x+y) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hv (le_max_left _ _)))
      (Nat.mul_le_mul_right _ (hv (le_max_right _ _)))
  induction h with
  | atom h => exact hatom _ _ _ _ h
  | @poly n p =>
    exact (Cost.poly p).enlarge (Nat.le_add_right _ _) (by
      simpa only [one_mul] using Nat.mul_le_mul_right p.totalDegree (hp n))
  | enlarge _ hF hD ih => exact ih.enlarge (hfmt hF) (Nat.mul_le_mul (hv hF) hD)
  | compl _ ih => exact ih.compl
  | project _ ih => exact ih.project
  | first _ ih =>
    exact ih.first.enlarge (hcyl _) (Nat.mul_le_mul_right _ (hv (Nat.le_add_right _ _)))
  | last _ ih =>
    exact ih.last.enlarge (hcyl _) (Nat.mul_le_mul_right _ (hv (Nat.le_add_right _ _)))
  | union _ _ ih₁ ih₂ =>
    exact (ih₁.union ih₂).enlarge (max_le (hfmt (le_max_left _ _)) (hfmt (le_max_right _ _)))
      (hsum _ _ _ _)
  | inter _ _ ih₁ ih₂ =>
    exact (ih₁.inter ih₂).enlarge (max_le (hfmt (le_max_left _ _)) (hfmt (le_max_right _ _)))
      (hsum _ _ _ _)

/-- The unrestricted real exponential has arity two. -/
def expGraph : Set (RealSpace 2) := {x | x 1 = Real.exp (x 0)}

/-- At offset zero these are the assigned costs of Theorem 1.2.
Offset one uses the initial cost of the scalar rule `z = y`. -/
inductive Atoms (offset : ℕ) : Assignment where
  | ln {n k : ℕ} {C : Cell n} {δ : ℝ} {f : Space n → ℂ} :
      GraphBudget C δ f k → Atoms offset (n+1) (graph C f) (max 2 (max k (n+1))) 1
  | exp : Atoms offset 2 expGraph (2 + offset) 1

theorem lnExp_arity {n F D offset : ℕ} {X : Set (RealSpace n)}
    (h : Cost (Atoms offset) n X F D) : n ≤ F :=
  arity_le (by intro n X F D hX; cases hX <;> omega) h

/-- The generator reduction preserves degree through arbitrarily
nested Boolean operations and projections. -/
theorem exp_shift {n F D : ℕ} {X : Set (RealSpace n)}
    (h : Cost (Atoms 0) n X F D) : Cost (Atoms 1) n X (F+1) D := by
  have hatom : ∀ n X F D, Atoms 0 n X F D → Cost (Atoms 1) n X (F+1) (1*D) := by
    intro n X F D hx
    cases hx with
    | ln hc => exact (Cost.atom (Atoms.ln hc)).enlarge (Nat.le_succ _) le_rfl
    | exp => exact Cost.atom Atoms.exp
  simpa only [one_mul] using
    change_generators (fun _ => 1) (fun _ => 1) monotone_const monotone_const
      (fun _ => le_rfl) hatom h

theorem exp_retain {n F D : ℕ} {X : Set (RealSpace n)}
    (h : Cost (Atoms 1) n X F D) : Cost (Atoms 0) n X F D := by
  have hatom : ∀ n X F D, Atoms 1 n X F D → Cost (Atoms 0) n X (F+0) (1*D) := by
    intro n X F D hx
    cases hx with
    | ln hc => exact Cost.atom (Atoms.ln hc)
    | exp => exact (Cost.atom Atoms.exp).enlarge (by decide) le_rfl
  simpa only [add_zero, one_mul] using
    change_generators (fun _ => 0) (fun _ => 1) monotone_const monotone_const
      (fun _ => le_rfl) hatom h

/-- The sets generated by real polynomial equations, LN graphs
and unrestricted exponentiation under the sharp operations. -/
def Definable {n : ℕ} (X : Set (RealSpace n)) : Prop :=
  ∃ F D, Cost (Atoms 0) n X F D

theorem definable_iff_offset_one {n : ℕ} (X : Set (RealSpace n)) :
    Definable X ↔ ∃ F D, Cost (Atoms 1) n X F D :=
  ⟨fun ⟨f, d, h⟩ => ⟨f+1, d, exp_shift h⟩, fun ⟨f, d, h⟩ => ⟨f, d, exp_retain h⟩⟩

/-- Counts *all* topological components and gives infinity for
an infinite component space. -/
noncomputable def b₀ {n : ℕ} (X : Set (RealSpace n)) : ℕ∞ :=
  ENat.card (ConnectedComponents X)

/-- The component assertion of Theorem 1.2 for a given assignment.
The same exponent works in every dimension and for every presentation. -/
def ComponentBound (A : Assignment) : Prop :=
  ∃ E : ℕ → ℕ, Primrec E ∧ Monotone E ∧
    ∀ n X F D, A n X F D → b₀ X ≤ (↑((D+2)^E F) : ℕ∞)

/-- The all-dimensions component target. This is a proposition, not
a theorem. It involves no Pfaffian format or modulus parameter. -/
def LNExpBound : Prop := ComponentBound (Cost (Atoms 0))

/-- Only the final regrading step of Theorem 1.2. Establishing
the bound at offset one requires the earlier sections of the paper. -/
theorem exp_regrade (h : ComponentBound (Cost (Atoms 1))) : LNExpBound := by
  obtain ⟨E, hE, hm, hb⟩ := h
  refine ⟨fun F => E (F+1), hE.comp Primrec.succ, ?_, ?_⟩
  · exact fun _ _ h => hm (Nat.add_le_add_right h 1)
  · exact fun n X F D h => hb n X (F+1) D (exp_shift h)

end SharpLN.Filtration
