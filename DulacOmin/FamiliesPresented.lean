module

public import DulacOmin.FamiliesWritten
public import Hilbert16.Interior.Presented

@[expose] public section

/-!
# Arbitrary labels for the finite partition

The source does not impose definability on its parameter assignment.
Keep this assignment separate from the definable family of sets.
Finite unions concatenate labels, retaining independent parameters.
-/

noncomputable section
open Set Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge
namespace DulacOmin

variable {α P X Y E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {T : Set Atom}

theorem compactData_definable {D : Datum P X Y} {u : P × X → E} {K : Set (P × X)}
    (hc : ComponentTheorem T) (h : Projection.CompactData D u K) :
    Definable T {w : P × E | w.2 ∈ Projection.output D id u w.1} := by
  have hs := closure_minimal h.inside h.compact.isClosed
  have hk := h.compact.of_isClosed_subset isClosed_closure hs
  have hw : Written (defAtoms T) D :=
    ⟨Code.compact D.dom.isOpen hk (h.eqn.mono hs),
      fun i => Code.compact D.dom.isOpen hk ((h.margins i).mono hs)⟩
  obtain ⟨hD, hf⟩ := written_definable hc hw
  obtain ⟨W, _, hW, _, hu⟩ := compact_analytic_graph (T := T) h.compact h.analytic
  let S := D.dom.U ∩ D.f ⁻¹' {0}
  have hS : Definable T S := hf.preimage .origin
  have hu' : DefMap T S u :=
    DefMap.restrict hu hS (inter_subset_left.trans (h.inside.trans hW))
  let out := fun z : P × X => (z.1, u z)
  have hd : DefMap T S out := (DefMap.var.fst.restrict hS (subset_univ _)).pair hu'
  have he : {w : P × E | w.2 ∈ Projection.output D id u w.1} = out '' S := by
    ext w
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨(w.1, x), hx, Prod.ext rfl he⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, hv, rfl⟩
  rw [he]
  exact hd.image

/-- Only the set in label space times phase space must be definable. -/
structure Labelled (T : Set Atom) (s : α → Set E) where
  label : FiniteSpace
  value : α → label.X
  family : Set (label.X × E)
  definable : Definable T family
  exact_at : ∀ a x, (value a, x) ∈ family ↔ x ∈ s a

def Labelled.union {s t : α → Set E} (h : Labelled T s) (k : Labelled T t) :
    Labelled T (fun a => s a ∪ t a) where
  label := space (h.label.X × k.label.X)
  value a := (h.value a, k.value a)
  family := {w | (w.1.1, w.2) ∈ h.family ∨ (w.1.2, w.2) ∈ k.family}
  definable := by
    let d := DefMap.var (T := T) (X := (h.label.X × k.label.X) × E)
    exact ((d.fst.fst.pair d.snd).test h.definable).union
      ((d.fst.snd.pair d.snd).test k.definable)
  exact_at a x := or_congr (h.exact_at a x) (k.exact_at a x)

theorem presented_labelled (hc : ComponentTheorem T) {s : α → Set E}
    (hs : Projection.Presented s) : Nonempty (Labelled T s) := by
  induction hs with
  | empty => exact ⟨⟨space ℝ, fun _ => 0, ∅, .empty, fun _ _ => Iff.rfl⟩⟩
  | basic h =>
    obtain ⟨D, p, u, K, h⟩ := h
    exact ⟨⟨space _, p, _, compactData_definable hc h, fun _ _ => Iff.rfl⟩⟩
  | union _ _ h k =>
    obtain ⟨h⟩ := h
    obtain ⟨k⟩ := k
    exact ⟨h.union k⟩

end DulacOmin
