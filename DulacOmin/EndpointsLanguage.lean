module

public import DulacOmin.EndpointsGerms
public import DulacOmin.FirstOrder

@[expose] public section

/-!
# The first-order expansion by all transition germs

The ordered real field includes every restricted analytic function
on every compact box. Each transition representative has a binary
graph predicate and a zero-extended unary function. The graph-only
language can omit the latter and the exponential. Extra relation
symbols, e.g. joint family graphs, can have arbitrary finite arities.
-/

noncomputable section
open Set FirstOrder.Language.Structure Hilbert16.Interior.Bridge
namespace DulacOmin.Named

abbrev Predicates := ∀ n : ℕ, Set (Set (Fin n → ℝ))

def allRelations (T : Set Atom) : Predicates := fun _ => {S | Definable T S}

inductive Operations (D : Set (ℝ → ℝ)) (d : D → ℝ) (extended : Bool) : ℕ → Type
  | constant (a : ℝ) : Operations D d extended 0
  | add : Operations D d extended 2
  | mul : Operations D d extended 2
  | neg : Operations D d extended 1
  | restricted {n : ℕ} (a b : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ)
      (hf : AnalyticOnNhd ℝ f (Icc a b)) : Operations D d extended n
  | exp (h : extended = true) : Operations D d extended 1
  | transition (h : extended = true) (R : Representative D d) : Operations D d extended 1

inductive Relations (D : Set (ℝ → ℝ)) (d : D → ℝ) (P : Predicates) : ℕ → Type
  | lt : Relations D d P 2
  | transition (R : Representative D d) : Relations D d P 2
  | extra {n : ℕ} (S : Set (Fin n → ℝ)) (h : S ∈ P n) : Relations D d P n

def language (D : Set (ℝ → ℝ)) (d : D → ℝ) (extended : Bool) (P : Predicates) :
    FirstOrder.Language where
  Functions := Operations D d extended
  Relations := Relations D d P

variable {T : Set Atom} {D : Set (ℝ → ℝ)} {d : D → ℝ} {extended : Bool} {P : Predicates}

def opVal : {n : ℕ} → Operations D d extended n → (Fin n → ℝ) → ℝ
  | _, .constant a, _ => a
  | _, .add, x => x 0 + x 1
  | _, .mul, x => x 0 * x 1
  | _, .neg, x => -x 0
  | _, .restricted a b f _, x => (Icc a b).indicator f x
  | _, .exp _, x => Real.exp (x 0)
  | _, .transition _ R, x => R.total (x 0)

def relVal : {n : ℕ} → Relations D d P n → (Fin n → ℝ) → Prop
  | _, .lt, x => x 0 < x 1
  | _, .transition R, x => (x 0,x 1) ∈ R.graph
  | _, .extra S _, x => x ∈ S

instance : (language D d extended P).Structure ℝ where
  funMap := opVal
  RelMap := relVal

def Minimal (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ A S : Set ℝ, A.Definable₁ L S → Wilkie.UnaryPieceDecomposable S

theorem interprets (hd : ∀ f : D, 0 < d f ∧ DefMap T (Ioo 0 (d f)) f.val)
    (hP : ∀ n, P n ⊆ allRelations T n) : Interprets T (language D d extended P) := by
  have p {n} (i : Fin n) : DefMap T univ (fun x : Fin n → ℝ => x i) :=
    DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  constructor
  · intro n f
    change DefMap T univ (opVal f)
    cases f with
    | constant a => exact DefMap.const a
    | add => exact (p 0).add (p 1)
    | mul => exact (p 0).smul (p 1)
    | neg =>
      exact ((DefMap.const (0:ℝ)).sub (p 0)).congr (fun _ _ => zero_sub _)
    | restricted a b f hf => exact (expandsRanExp T).2.2.2.2.2 _ a b f hf
    | exp h => exact (p 0).map (expandsRanExp T).2.2.2.2.1
    | transition h R => exact (p 0).map (R.total_definable (hd _).1 (hd _).2)
  intro n r
  change Definable T {x | relVal r x}
  cases r with
  | lt => exact (p 0).less (p 1)
  | transition R => exact ((p 0).pair (p 1)).test (R.definable (hd _).1 (hd _).2).graph
  | extra S hs => exact hP _ hs

/-- All symbols use the same radii, independently of which additional
definable predicates are included. Parameters are unrestricted. -/
theorem ominimal (hm : OMinimal T) (hd : ∀ f ∈ D, ∃ δ > 0, DefMap T (Ioo 0 δ) f) :
    ∃ d : D → ℝ, (∀ f, 0 < d f) ∧ ∀ extended P, (∀ n, P n ⊆ allRelations T n) →
      Minimal (language D d extended P) := by
  choose d h₀ hD using fun f : D => hd f.val f.property
  refine ⟨d,h₀,fun e P hP A S h => ?_⟩
  exact (interprets (fun f => ⟨h₀ f,hD f⟩) hP).unary hm h

theorem elementary (hm : OMinimal T) (h : ∀ X o, SaddleOrNode X o → IndividualPassage T X o) :
    ∃ d : elementaryGerms → ℝ, (∀ f, 0 < d f) ∧
      Minimal (language elementaryGerms d false (fun _ => ∅)) ∧
      Minimal (language elementaryGerms d true (allRelations T)) := by
  obtain ⟨d,hd,hL⟩ := ominimal hm (elementary_graphs h)
  exact ⟨d,hd,hL _ _ (fun _ => empty_subset _),hL _ _ (fun _ => Subset.rfl)⟩

/-- Naming a relation in real coordinates. The quantification includes
all linear coordinate isomorphisms, as well as noninvertible substitutions. -/
def Names (L : FirstOrder.Language) [L.Structure ℝ] {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) : Prop :=
  ∀ n (e : (Fin n → ℝ) →L[ℝ] X), ∃ r : L.Relations n, ∀ x, RelMap r x ↔ e x ∈ S

theorem names {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} (h : Definable T S) : Names (language D d extended (allRelations T)) S := by
  intro n e
  exact ⟨Relations.extra _ (h.pull e),fun _ => Iff.rfl⟩

end DulacOmin.Named
