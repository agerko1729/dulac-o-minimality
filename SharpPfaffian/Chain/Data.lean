module

public import SharpLN.CompactProducts
public import SharpLN.FormulaCopy
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# Relative triangular chains with partially defined rules

A rule can use any list of input and prefix coordinates. Only
attained arguments must belong to its domain. The coefficients
themselves need not have continuous extensions. The costs refer
to their original graphs with potentially omitted arguments.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set

namespace Chain

variable {p n a : ℕ}

/-- Select the variables used by a coefficient. -/
def read (s : Fin a → Fin p ⊕ Fin n) (x : RealSpace p) (y : RealSpace n) : RealSpace a :=
  Sum.elim x y ∘ s

structure Rule (p n : ℕ) (i : Fin n) where
  arity : ℕ
  slot : Fin arity → Fin p ⊕ Fin n
  causal : ∀ t j, slot t = Sum.inr j → j.val ≤ i.val
  domain : Set (RealSpace arity)
  value : RealSpace arity → ℝ

namespace Rule

variable {i : Fin n} (r : Rule p n i)

def args (x : RealSpace p) (y : RealSpace n) := read r.slot x y

def graph (r : Rule p n i) := sectionGraph r.domain r.value

theorem agree (x : RealSpace p) {y z : RealSpace n} (h : ∀ j, j.val ≤ i.val → y j = z j) :
    r.args x y = r.args x z := by
  funext t
  unfold args read
  simp only [Function.comp_apply]
  cases he : r.slot t with
  | inl j => rfl
  | inr j => exact h j (r.causal _ _ he)

/-- The literal state-only prefix used for LN-Pfaffian generators. -/
def states (i : Fin n) (U : Set (RealSpace (i.val+1))) (b : RealSpace (i.val+1) → ℝ) :
    Rule p n i where
  arity := i.val+1
  slot := fun j => .inr (Fin.castLE i.isLt j)
  causal := by
    intro t j h
    replace h := Sum.inr.inj h
    subst j
    exact Nat.le_of_lt_succ t.isLt
  domain := U
  value := b

end Rule

/-- Actual solution data. The rule domains only have to contain
the corresponding attained arguments. -/
structure Data (p n : ℕ) where
  domain : Set (RealSpace p)
  open_set : IsOpen domain
  f : RealSpace p → RealSpace n
  solution : ∀ x ∈ domain, ContDiffAt ℝ 1 f x
  rule : (i : Fin n) → Fin p → Rule p n i
  defined : ∀ i j x, x ∈ domain → (rule i j).args x (f x) ∈ (rule i j).domain
  equation : ∀ i x, x ∈ domain → ∀ u, fderiv ℝ (fun y => f y i) x u =
    ∑ j, (rule i j).value ((rule i j).args x (f x)) * u j

namespace Data

variable (g : Data p n)

def graph : Set (RealSpace (p+n)) :=
  {z | project (left p n) z ∈ g.domain ∧ project (right p n) z = g.f (project (left p n) z)}

/-- Output, test or pullback with all input, chain, and free
coordinates available. Coordinates may be omitted or repeated. -/
def test {r a : ℕ} (s : Fin a → Fin (p+r) ⊕ Fin n) (B : Set (RealSpace a)) :
    Set (RealSpace (p+r)) :=
  {z | project (left p r) z ∈ g.domain ∧ read s z (g.f (project (left p r) z)) ∈ B}

def coord (i : Fin n) : RealSpace p → ℝ := fun x => g.f x i

def coordGraph (i : Fin n) := sectionGraph g.domain (g.coord i)

/-- Individual costs bounded by D suffice, so the sum-of-degrees
charge of the paper is available as well. -/
structure Charged (A : Assignment) (F D : ℕ) : Prop where
  arity : p+n ≤ F
  positive : 0 < D
  domain : Cost A p g.domain F D
  rule : ∀ i j, Cost A ((g.rule i j).arity+1) (g.rule i j).graph F D

end Data

inductive Graphs (A : Assignment) : Assignment where
  | graph {p n F D : ℕ} (g : Data p n) : g.Charged A F D → Graphs A (p+n) g.graph F D
  | test {p n r a F D : ℕ} (g : Data p n) (s : Fin a → Fin (p+r) ⊕ Fin n) (B : Set (RealSpace a)) :
      g.Charged A F D → p+r ≤ F → Cost A a B F D → Graphs A (p+r) (g.test s B) F D

end Chain

end SharpLN.Extension
