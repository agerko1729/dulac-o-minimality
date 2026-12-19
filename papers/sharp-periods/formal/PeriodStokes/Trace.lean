module

public import PeriodStokes.Tame

@[expose] public section

/-!
# Compact semialgebraic images of finite singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Chains Boxes
open scoped Classical

variable {n m N : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)}

def trace (S : Finset (Simp X n)) := ⋃ σ : S, range σ.val

theorem trace_compact (S : Finset (Simp X n)) : IsCompact (trace S) :=
  isCompact_iUnion (fun σ : S => isCompact_range σ.val.continuous)

theorem range_signs {σ : Simp X n} (h : Signs (mapGraph (simplex n) (sample (f.comp σ))) N) :
    Signs (range (f.comp σ)) (Tests.projectCost (m+n) N) := by
  have h' := Tests.graph_pull h (Copy.right m n) (Copy.left m n)
  have he : range (f.comp σ) = {y | ∃ x ∈ simplex n, y = sample (f.comp σ) x} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(exit x).val,(exit x).property,congrArg (f.comp σ) (coord_tail x).symm⟩
    · rintro ⟨x,_,rfl⟩
      exact mem_range_self _
  rw [he]
  change Signs {z | suffix z ∈ simplex n ∧ initial z = sample (f.comp σ) (suffix z)} N at h'
  simpa only [mem_ofPred_eq,initial_append,suffix_append] using Tests.exBlock h'

theorem trace_signs {S : Finset (Simp X n)} (h : ∀ σ ∈ S, Signs (mapGraph (simplex n) (sample (f.comp σ))) N) :
    Signs (f '' trace S) (S.card * Tests.projectCost (m+n) N) := by
  have hh := Tests.compl (Tests.all (fun σ : S => Tests.compl (range_signs (h σ.val σ.prop))))
  have he : f '' trace S = {x | ∀ σ : S, x ∉ range (f.comp σ.val)}ᶜ := by
    ext y
    simp only [trace,mem_image,mem_iUnion,mem_range,mem_compl_iff,mem_ofPred_eq,not_forall,not_not,
      ContinuousMap.comp_apply]
    aesop
  rw [he]
  simpa only [Fintype.card_coe] using hh

theorem trace_budget {S : Finset (Simp X n)} (h : ∀ σ ∈ S, σ ∈ tame f n) :
    ∃ N, Signs (f '' trace S) N := by
  have ht (σ : S) : ∃ d, Signs (mapGraph (simplex n) (sample (f.comp σ.val))) d := h σ σ.prop
  choose d hd using ht
  exact ⟨_,trace_signs (N := Finset.univ.sup d) (fun σ hσ =>
    (hd ⟨σ,hσ⟩).mono (Finset.le_sup (Finset.mem_univ _)))⟩

theorem trace_supported (S : Finset (Simp X n)) {c : Chain X n} (hc : c.support ⊆ S) :
    c ∈ supports (within (trace S) n) :=
  fun σ hσ x => mem_iUnion_of_mem (⟨σ,hc hσ⟩ : S) (mem_range_self x)

end SharpPeriods.Stokes
