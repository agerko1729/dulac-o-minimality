module

public import PeriodFilling.Absolute
public import PeriodFilling.Cost

@[expose] public section

/-!
# A common list of simplices for all coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {X : Type} [TopologicalSpace X] {α : Type} {u : X → Vector α} {n p : ℕ} {N : Budget}

def Fillers (S : Finset (Simp X n)) (T : Finset (Simp X (n+1))) :=
  ∀ c : Chain X n, c.support ⊆ S → Bounds c → ∃ b, boundary X n b = c ∧ b.support ⊆ T

/-- Choose fillings for a basis of the subspace of bounding
chains supported on the given list. Their combined supports
work for all coefficients. -/
theorem finite_list (S : Finset (Simp X n)) (hs : Fits N p S.card)
    (hf : ∀ c : Chain X n, c.support ⊆ S → Bounds c → ∃ b, boundary X n b = c ∧ Cost N p u b) :
    ∃ T : Finset (Simp X (n+1)), Fits N (p+1) T.card ∧ (∀ σ ∈ T, Priced N p (u ∘ σ)) ∧ Fillers S T := by
  let U := (↑S : Set (Simp X n))
  let M := Chains.matrix U
  let V := Submodule.comap M (boundary X n).range
  let B := Module.finBasis ℂ V
  let f := M.comp V.subtype
  have hh (i) : Bounds (f (B i)) := (B i).property
  choose w hw hW using fun i => hf (f (B i)) (matrix_supported U (B i).val) (hh i)
  let T := Finset.univ.biUnion (fun i => (w i).support)
  have hb : Fits N p (Finset.univ : Finset (Fin (Module.finrank ℂ V))).card := by
    apply hs.down
    simpa [U] using Submodule.finrank_le V
  refine ⟨T,collection_count _ _ hb (fun i _ => (hW i).count),?_,?_⟩
  · intro σ hσ
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hσ
    exact (hW i).test σ hi
  intro c hc h
  have he : M (extract U c) = c := matrix_extract hc
  have hl : extract U c ∈ V := by
    change M _ ∈ (boundary X n).range
    rw [he]
    exact h
  let v : V := ⟨extract U c,hl⟩
  refine ⟨∑ i, B.repr v i • w i,?_,?_⟩
  · simp only [map_sum,map_smul,hw]
    simpa only [map_sum,map_smul] using (congrArg f (B.sum_repr v)).trans he
  change _ ∈ supports (↑T : Set (Simp X (n+1)))
  refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ ?_)
  exact fun _ hτ => Finset.mem_biUnion.mpr ⟨i,hi,hτ⟩
end SharpPeriods.Filling
