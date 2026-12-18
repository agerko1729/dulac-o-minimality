module
public import Orders
public import Speissegger.Answer.Language

/-! # Interpreting the ordered field and extra predicates in the common structure -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Orders
set_option autoImplicit false

theorem interpretation {P : Question.Predicates} (h : ∀ k S, S ∈ P k → Definable sourceAtoms S) :
    Interprets sourceAtoms (fieldLanguage P) := by
  have p {n} (i : Fin n) : DefMap sourceAtoms univ (fun x : Fin n → ℝ => x i) :=
    DefMap.linear (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  constructor
  · intro n f
    change DefMap sourceAtoms univ (val f)
    cases f with
    | add => exact (p 0).add (p 1)
    | mul => exact (p 0).smul (p 1)
  intro n r
  change Definable sourceAtoms {x | Question.holds r x}
  cases r with
  | less => exact (p 0).less (p 1)
  | named S hS => exact h _ S hS

theorem pure_interpretation : Interprets sourceAtoms pure := interpretation (fun _ _ h => h.elim)

variable {L : FirstOrder.Language.{0,0}} [L.Structure ℝ]
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem Defined.source {S : Set X} (h : Defined L S) (hL : Interprets sourceAtoms L) :
    Definable sourceAtoms S := by
  obtain ⟨n,T,e,ht,rfl⟩ := h.given
  exact (hL.definable ht).pull e

theorem Map.source {f : X → Y} (h : Map L f) (hL : Interprets sourceAtoms L) :
    DefMap sourceAtoms univ f := h.graph.source hL

end Speissegger.Orders
