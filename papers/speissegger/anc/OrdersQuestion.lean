module
public import Speissegger.FamilyQuestion

/-! # First-order descriptions over an ordered real field -/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Orders
set_option autoImplicit false

inductive Op : ℕ → Type where
  | add : Op 2
  | mul : Op 2

/-- All real parameters are allowed. Extra relation symbols name the sets in P. -/
def fieldLanguage (P : Question.Predicates) : FirstOrder.Language where
  Functions := Op
  Relations := Question.Predicate P

def val : {k : ℕ} → Op k → (Fin k → ℝ) → ℝ
  | _, .add, v => v 0 + v 1
  | _, .mul, v => v 0 * v 1

instance {P} : (fieldLanguage P).Structure ℝ where
  funMap := val
  RelMap := Question.holds

abbrev pure : FirstOrder.Language := fieldLanguage (fun _ => ∅)

/-- Definability of the ordered real field operations. -/
class Field (L : FirstOrder.Language.{0,0}) [L.Structure ℝ] : Prop where
  add : (univ : Set ℝ).DefinableFun L (fun v : Fin 2 → ℝ => v 0 + v 1)
  mul : (univ : Set ℝ).DefinableFun L (fun v : Fin 2 → ℝ => v 0 * v 1)
  lt : (univ : Set ℝ).Definable₂ L {p : ℝ × ℝ | p.1 < p.2}

/-- Definable in Cartesian coordinates, including all linear substitutions. -/
def Defined (L : FirstOrder.Language.{0,0}) [L.Structure ℝ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) :=
  ∀ (ι : Type) [Fintype ι] (e : (ι → ℝ) →ₗ[ℝ] X), (univ : Set ℝ).Definable L (e ⁻¹' S)

/-- A total map with definable graph. -/
def Map (L : FirstOrder.Language.{0,0}) [L.Structure ℝ]
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) :=
  Defined L (Question.graph univ f)

end Speissegger.Orders
