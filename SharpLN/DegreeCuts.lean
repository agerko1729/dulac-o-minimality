module

public import SharpLN.ConeBranch
public import SharpLN.CutMatrix
public import SharpLN.DegreeOrientation

/-!
# A nested arrangement on a regular compact patch

Age zero cuts define the compact clipping region. Later
cuts label the directions on faces. The direction only
depends on the set of active cuts and the signs of the
other cuts that were introduced by this stage.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Set Filter Function Module
open scoped Topology

noncomputable section

structure Word {I : Type*} (age : I → ℕ) (n : ℕ) where
  pick : Fin n → I
  neg : Finset I
  unique : Injective pick
  born : ∀ i, age (pick i) ≤ i.val
  assigned : ∀ i ∈ neg, 0 < age i ∧ age i ≤ n

variable {I X E : Type*} [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Word

variable {age : I → ℕ} {n : ℕ} (u : Word age n)

def root (age : I → ℕ) : Word age 0 where
  pick := Fin.elim0
  neg := ∅
  unique i := i.elim0
  born i := i.elim0
  assigned := by simp

def active (j : ℕ) : Finset I := (Finset.univ.filter (fun i : Fin n => i.val < j)).image u.pick

def labels (j : ℕ) := u.neg.filter (fun i => age i ≤ j) \ u.active j

def ray (d : Finset I → Finset I → E) (i : Fin n) := d (u.active (i.val+1)) (u.labels (i.val+1))

def rays (d : Finset I → Finset I → E) : Params n →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i : Params n →L[ℝ] ℝ).smulRight (u.ray d i)

def signed (H : I → X → ℝ) (i : I) (x : X) := if i ∈ u.neg then -H i x else H i x

def cuts (H : I → X → ℝ) (x : X) (i : Fin n) := u.signed H (u.pick i) x

def closed (H : I → X → ℝ) : Set X :=
  {x | u.cuts H x = 0 ∧ ∀ i, age i ≤ n → 0 ≤ u.signed H i x}

def face (H : I → X → ℝ) : Set X :=
  {x | x ∈ u.closed H ∧ ∀ i, age i ≤ n → i ∉ u.active n → H i x ≠ 0}

end Word

variable [TopologicalSpace X]

/-- The smooth tests are written in the coordinates of the
top map. Only its compact clipping region is tested. -/
structure Arrangement (g : X → E) (age : I → ℕ) (H : I → X → ℝ)
    (d : Finset I → Finset I → E) (l : E →L[ℝ] ℝ) where
  compact : IsCompact ((Word.root age).closed H)
  chart : ∀ x ∈ (Word.root age).closed H, TargetChart g x
  smooth : ∀ x hx i, ContDiffAt ℝ 1 (H i ∘ (chart x hx).inv) (g x)
  crossing : ∀ x hx n (a : Fin n → I), Injective a → (∀ j, H (a j) x = 0) →
    Surjective (fderiv ℝ (fun y i => H (a i) ((chart x hx).inv y)) (g x))
  transverse : ∀ x hx n (u : Word age n), x ∈ u.closed H →
    Injective ((fderiv ℝ (u.cuts H ∘ (chart x hx).inv) (g x)).comp (u.rays d))
  positive : ∀ n (u : Word age n) i, (u.closed H).Nonempty → 1/2 ≤ l (u.ray d i)

def LowerBound (g : X → E) (age : I → ℕ) (H : I → X → ℝ) (d : Finset I → Finset I → E)
    (k N : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ k → ∀ (u : Word age n) y,
    {x ∈ u.face H | y - g x ∈ (u.rays d).range}.encard ≤ N

def flagCount (k m : ℕ) := (k+1)*(m+1)^k*2^m

end

end SharpLN.FiberDescent.Degree
