module

public import SharpLN.PresentationDepth
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# From local presentation costs to sharp operation costs (§9.2)

A presentation may use auxiliary compact sets. The relation `P` records
presentation costs of actual sets of real tuples, including the cost
of any compactification. This file only requires a one-step presentation
estimate for an entire Boolean block and for a single coordinate operation.
No bound on Boolean depth, nor on the degree of each expression in
terms of format alone, is assumed.
-/

namespace SharpLN.Presentation

open Filtration LN

set_option autoImplicit false

/-- The two majorants keep format and degree exponent separate. The
geometric construction of these local bounds is an independent obligation. -/
structure LocalBounds (A P : Assignment) (u v : ℕ → ℕ) : Prop where
  arity : ∀ n X F D, A n X F D → n ≤ F
  positive : ∀ n X F D, A n X F D → 0 < D
  enlarge : ∀ {n X F D F' D'}, P n X F D → F ≤ F' → D ≤ D' → P n X F' D'
  atom : ∀ {n X F D k d}, A n X k d → k ≤ F → d ≤ D → P n X (u F) ((D+2)^v F)
  poly : ∀ {n F D} (p : MvPolynomial (Fin n) ℝ),
    n ≤ F → p.totalDegree ≤ D → P n (zeros p) (u F) ((D+2)^v F)
  boolean : ∀ {n X F D} (l : List (Set (RealSpace n))), n ≤ F →
    Depends X l → (∀ Y ∈ l, P n Y F D) → P n X (u F) ((l.length*D+2)^v F)
  coord : ∀ {n m X Y F D}, n ≤ F → m ≤ F → Coord X Y → P n X F D →
    P m Y (u F) ((D+2)^v F)

/-- Update the format and degree exponent. -/
def step (u v : ℕ → ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + u p.1, (p.2 + 2) * (v p.1 + 1))

/-- Bounds after at most `i` layers, including conversion of the leaves. -/
def budget (u v : ℕ → ℕ) (F i : ℕ) : ℕ × ℕ :=
  Nat.rec (F + u F, v F) (fun _ p => step u v p) i

/-- Maximum pair needed for any sharp expression of format `F`. -/
def finalBudget (u v : ℕ → ℕ) (F : ℕ) : ℕ × ℕ :=
  budget u v F (4*F+1)

variable {u v : ℕ → ℕ}

theorem budget_primrec (hu : Primrec u) (hv : Primrec v) : Primrec₂ (budget u v) := by
  have hs : Primrec (step u v) :=
    (Primrec.nat_add.comp .fst (hu.comp .fst)).pair
      (Primrec.nat_mul.comp (Primrec.nat_add.comp .snd (.const _))
        (Primrec.succ.comp (hv.comp .fst)))
  exact Primrec.nat_rec ((Primrec.nat_add.comp .id hu).pair hv)
    (hs.comp₂ (Primrec.snd.comp₂ .right))

theorem finalBudget_primrec (hu : Primrec u) (hv : Primrec v) : Primrec (finalBudget u v) :=
  (budget_primrec hu hv).comp .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const _) .id))

theorem budget_succ (u v : ℕ → ℕ) (F i : ℕ) :
    budget u v F (i+1) = step u v (budget u v F i) := rfl

/-- In particular the formats queried never depend on the input exponent. -/
theorem budget_format_independent (u v v' : ℕ → ℕ) (F i : ℕ) :
    (budget u v F i).1 = (budget u v' F i).1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [budget_succ, step, ih]

theorem budget_mono_depth (u v : ℕ → ℕ) (F : ℕ) : Monotone (budget u v F) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [budget_succ]
  exact ⟨Nat.le_add_right _ _, (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))⟩

theorem budget_format_le (u v : ℕ → ℕ) (F i : ℕ) : F ≤ (budget u v F i).1 :=
  (Nat.le_add_right F (u F)).trans (budget_mono_depth u v F (Nat.zero_le i)).1

theorem budget_mono_format (hu : Monotone u) (hv : Monotone v) (i : ℕ) :
    Monotone (fun F => budget u v F i) := by
  intro F K hFK
  induction i with
  | zero => exact ⟨Nat.add_le_add hFK (hu hFK), hv hFK⟩
  | succ i ih =>
    exact ⟨Nat.add_le_add ih.1 (hu ih.1),
      Nat.mul_le_mul (Nat.add_le_add_right ih.2 2) (Nat.succ_le_succ (hv ih.1))⟩

theorem finalBudget_mono (hu : Monotone u) (hv : Monotone v) : Monotone (finalBudget u v) := by
  intro F K h
  exact (budget_mono_format hu hv (4*F+1) h).trans
    (budget_mono_depth u v K (show 4*F+1 ≤ 4*K+1 by omega))

/-- The number of operands multiplies the current degree. One extra
unit is allowed for a coordinate operation when the degree is zero. -/
theorem overhead {N D : ℕ} (hN : N ≤ D+1) (s : ℕ) :
    N*(D+2)^s+2 ≤ (D+2)^(s+2) := by
  have h : 0 < (D+2)^s := by positivity
  have hsq : D+3 ≤ (D+2)^2 := by
    rw [pow_two]
    have hm := Nat.mul_le_mul_right (D+2) (show 2 ≤ D+2 by omega)
    omega
  calc
    N*(D+2)^s+2 ≤ (D+1)*(D+2)^s + 2*(D+2)^s :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hN) (Nat.le_mul_of_pos_right _ h)
    _ = (D+3)*(D+2)^s := by rw [← Nat.add_mul]
    _ ≤ (D+2)^2 * (D+2)^s := Nat.mul_le_mul_right _ hsq
    _ = _ := by rw [pow_add, mul_comm]

private theorem degree_step {N D : ℕ} (hN : N ≤ D+1) (s e : ℕ) :
    (N*(D+2)^s+2)^e ≤ (D+2)^((s+2)*(e+1)) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_left (overhead hN s) e).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.le_succ e))


private theorem degree_coord (D s e : ℕ) :
    ((D+2)^s+2)^e ≤ (D+2)^((s+2)*(e+1)) := by
  simpa only [one_mul] using degree_step (show 1 ≤ D+1 by omega) s e

variable {A P : Assignment} {n F D i : ℕ} {X : Set (RealSpace n)}

theorem layer_bound (h : LocalBounds A P u v) (hl : Layer A F D i n X) :
    P n X (budget u v F i).1 ((D+2)^(budget u v F i).2) := by
  induction hl with
  | atom ha hk hd => exact h.enlarge (h.atom ha hk hd) (Nat.le_add_left _ _) le_rfl
  | poly p hn hd => exact h.enlarge (h.poly p hn hd) (Nat.le_add_left _ _) le_rfl
  | later _ hij ih =>
    have hle := budget_mono_depth u v F hij
    exact h.enlarge ih hle.1 (Nat.pow_le_pow_right (by positivity) hle.2)
  | @boolean i n X l hn hsize he _ ih =>
    have hb := h.boolean l (hn.trans (budget_format_le u v F i)) he ih
    exact h.enlarge hb (Nat.le_add_left _ _) (degree_step (hsize.trans (Nat.le_succ D)) _ _)
  | @coord i n m X Y hn hm hc _ ih =>
    have hb := budget_format_le u v F i
    exact h.enlarge (h.coord (hn.trans hb) (hm.trans hb) hc ih)
      (Nat.le_add_left _ _) (degree_coord D _ _)

/-- Uniform in expression depth and in the coefficients of the
polynomials. The local bounds need not be monotone for this step. -/
theorem cost_presentation (h : LocalBounds A P u v) (hX : Cost A n X F D) :
    P n X (finalBudget u v F).1 ((D+2)^(finalBudget u v F).2) :=
  layer_bound h (cost_layer h.arity h.positive hX)

/-- Composition of the presentation bound with a component estimate. -/
def exponent (u v E : ℕ → ℕ) (F : ℕ) : ℕ :=
  ((finalBudget u v F).2 + 2) * (E (finalBudget u v F).1 + 1)

theorem exponent_primrec {E : ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) (hE : Primrec E) :
    Primrec (exponent u v E) := by
  have h := finalBudget_primrec hu hv
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.snd.comp h) (.const _))
    (Primrec.succ.comp (hE.comp (Primrec.fst.comp h)))

theorem exponent_mono {E : ℕ → ℕ} (hu : Monotone u) (hv : Monotone v) (hE : Monotone E) :
    Monotone (exponent u v E) := by
  intro F K h
  have hh := finalBudget_mono hu hv h
  exact Nat.mul_le_mul (Nat.add_le_add_right hh.2 _) (Nat.succ_le_succ (hE hh.1))

/-- The quantified case follows from local presentations and the
component bound on presentations. Applies in every ambient arity. -/
theorem transfer (h : LocalBounds A P u v)
    (hu : Primrec u) (hv : Primrec v) (hmu : Monotone u) (hmv : Monotone v)
    (hc : ComponentBound P) : ComponentBound (Cost A) := by
  obtain ⟨E, hE, hmE, hbound⟩ := hc
  refine ⟨exponent u v E, exponent_primrec hu hv hE, exponent_mono hmu hmv hmE, ?_⟩
  intro n X F D hX
  refine (hbound _ _ _ _ (cost_presentation h hX)).trans ?_
  exact_mod_cast degree_coord D (finalBudget u v F).2 (E (finalBudget u v F).1)

end SharpLN.Presentation
