module

public import SharpLN.LNExpReduction
public import SharpLN.OriginalCost

@[expose] public section

/-!
# Tested products of original graphs

The factors can include unrestricted real exponential
graphs, LN graphs at their original charges, and free
real coordinates. The test set can be any Boolean
combination of the budgeted polynomial signs.
-/

namespace SharpLN.Presentation

open LN Annular Filtration Set

set_option autoImplicit false

noncomputable section

inductive OriginalBlocks : Blocks where
  | ln {n k : ℕ} {C : Cell n} {δ : ℝ} {g : Space n → ℂ} :
      OriginalCost.AtMost C δ g k → OriginalBlocks (n+1) univ (graph C g) (max 2 k) 1
  | exp : OriginalBlocks 2 univ expGraph 2 1

theorem BlockProduct.regradeGraphs {n b f d F : ℕ} {W H : Set (RealSpace n)}
    (h : BlockProduct OriginalBlocks n W H b f d) (hf : f ≤ F) :
    ∃ a ≤ Individual.bound (F+1), BlockProduct GraphBlocks n W H b a d := by
  have he : F ≤ Individual.bound (F+1) := by unfold Individual.bound; omega
  induction h with
  | free n => exact ⟨n,hf.trans he,.free n⟩
  | block h =>
    cases h with
    | exp => exact ⟨_,hf.trans he,.block .exp⟩
    | @ln n k C δ g hg =>
      obtain ⟨t,ht,hk⟩ := hg.exists_graph
      have hbudget := ht.individual.graph_budget (F := F+1) (by omega) (by omega)
      exact ⟨_,by omega,.block (.ln hbudget)⟩
  | prod p q ih iq =>
    obtain ⟨a,ha,hp⟩ := ih (le_trans (le_max_left _ _) hf)
    obtain ⟨b,hb,hq⟩ := iq (le_trans (le_max_right _ _) hf)
    exact ⟨_,max_le ha hb,.prod hp hq⟩

def OriginalProductEstimate (P : ℕ → ℕ) : Prop :=
  ∀ (n F D b f d : ℕ) (W H S : Set (RealSpace n)), BlockProduct OriginalBlocks n W H b f d →
    n ≤ F → b ≤ F → f ≤ F → Signs S D →
    ∀ (X : Type) [TopologicalSpace X] (w : RealSpace n → X), Continuous w →
      ENat.card (ConnectedComponents (w '' (S ∩ H))) ≤ ((D+2)^P F : ℕ)

theorem original_products_of_ordinary {E : ℕ → ℕ} (hp : Primrec E) (h : OrdinaryEstimate E) :
    ∃ P, Primrec P ∧ Monotone P ∧ OriginalProductEstimate P := by
  obtain ⟨P,pp,pm,hP⟩ := graph_products_of_ordinary hp h
  let Q := fun F => P (Individual.bound (F+1))
  have qp : Primrec Q := pp.comp (Individual.bound_primrec.comp .succ)
  have qm : Monotone Q := fun _ _ hf => pm (Individual.bound_mono (Nat.succ_le_succ hf))
  refine ⟨Q,qp,qm,?_⟩
  intro n F D b f d W H S hH hn hb hf hs X _ w hw
  have he : F ≤ Individual.bound (F+1) := by unfold Individual.bound; omega
  obtain ⟨a,ha,hG⟩ := hH.regradeGraphs hf
  exact hP n _ D b a d W H S hG (hn.trans he) (hb.trans he) ha hs X w hw

end
end SharpLN.Presentation

namespace SharpLN

theorem original_products_of_fibers (h : FiberDescent.FactoredFiberBound) :
    ∃ P, Primrec P ∧ Monotone P ∧ Presentation.OriginalProductEstimate P := by
  obtain ⟨E,hp,hE⟩ := ordinary_of_fibers h
  exact Presentation.original_products_of_ordinary hp hE

end SharpLN
