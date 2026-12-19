module

public import SharpPfaffian.Extension.Topology

@[expose] public section

/-!
# Generic continuity for partial functions

Apply cylindrical decomposition directly to the graph. On open
projected cells the continuous section agrees with the function
because the graph has singleton fibers.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Extension

open SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set Filter

open scoped Topology

variable {n : ℕ} {L A : Assignment} {H : ℕ → ℕ}
variable {U B : Set (RealSpace n)} {f : RealSpace n → ℝ}

/-- The conclusion uses the ambient neighborhood filter, even for a
partial function. Off the domain the implication is vacuous. -/
theorem Sharp.generic_continuity (h : Sharp L A H)
    (hg : Expressible A (sectionGraph U f)) :
    ∃ V : Set (RealSpace n), IsOpen V ∧ Dense V ∧ ∀ x ∈ V, x ∈ U → ContinuousAt f x := by
  obtain ⟨F, D, hx⟩ := hg
  obtain ⟨m, _, P, _⟩ := h.cells (n+1) 1 F D (fun _ => sectionGraph U f)
    (by decide) (fun _ => hx)
  let T (i : Fin m) := Fin.init '' P.part i
  have hc i : CellShape (T i) ∧ Layer (T i) (P.part i) := split_cell (P.cell i)
  let I := {i : Fin m // ¬ IsOpen (T i)}
  let V := ⋂ i : I, (closure (T i.val))ᶜ
  have ho : IsOpen V := isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl
  have hd : Dense V := dense_iInter_of_isOpen (fun _ => isClosed_closure.isOpen_compl)
    (fun i : I => (hc i.val).1.thin i.property)
  refine ⟨V, ho, hd, fun x hv hu => ?_⟩
  obtain ⟨i, hi⟩ := P.covers (Fin.snoc x (f x))
  have hi' : x ∈ T i := ⟨_, hi, Fin.init_snoc _ _⟩
  have hot : IsOpen (T i) := by
    by_contra he
    exact mem_iInter.mp hv (⟨i, he⟩ : I) (subset_closure hi')
  have hh : P.part i ⊆ sectionGraph U f := (P.compatible i 0).resolve_right (by
    intro hn
    exact Set.disjoint_left.mp hn hi (by simp [sectionGraph, hu]))
  obtain ⟨g, hgc, hgm⟩ := (hc i).2.exists_section
  have he : EqOn f g (T i) := by
    intro y hy
    have ht := (hh (hgm y hy)).2
    simpa using ht.symm
  exact ((hgc.congr he) x hi').continuousAt (hot.mem_nhds hi')

/-- On an open domain, the interior of a dense, definable
subset is still dense in the domain. -/
theorem Sharp.interior_relative (h : Sharp L A H) (hb : Expressible A B)
    (ho : IsOpen U) (hd : U ⊆ closure B) : U ⊆ closure (interior B) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V hv hx'
  obtain ⟨y, hy, hy'⟩ := (h.frontier hb).exists_mem_open (hv.inter ho) ⟨x, hx', hx⟩
  refine ⟨y, hy'.1, ?_⟩
  by_contra hh
  exact hy ⟨hd hy'.2, hh⟩

theorem dense_relative (hd : U ⊆ closure B) :
    Dense (B ∪ (closure U)ᶜ) := by
  intro x
  by_cases hx : x ∈ closure U
  · exact closure_mono subset_union_left (closure_minimal hd isClosed_closure hx)
  · exact subset_closure (.inr hx)

end SharpLN.Extension
