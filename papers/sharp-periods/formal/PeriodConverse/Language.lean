module

public import PeriodConverse.Equivalent
public import PeriodTemplates.Language

@[expose] public section

/-!
# First-order strength of the smooth moments
-/

namespace SharpPeriods.Converse

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Comparison with the language of integral templates and arbitrary cuts
-/

section Language

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles Volumes MvPolynomial

variable {n k m a b N r d : ℕ} {L : Assignment}

theorem Integrals.template (h : Integrals L) (Z : Templates.Family b a m N r) :
    Def L Z.graph ∧ Def L Z.locus := by
  obtain ⟨_,_,hn,q,hq,he⟩ := Z.template
  have hg : Def L Z.graph := by
    rw [Z.graph_eq]
    exact h.substituted (he ▸ Signs.of_formula q hn hq) Z.cut
  rw [Z.locus_eq]
  exact ⟨hg,hg.project_graph⟩

theorem Integrals.include_templates (h : Integrals L) (K : ℕ → ℕ) :
    Included (Templates.Integrals K) L := by
  apply of_atoms
  intro n S F D h'
  cases h' with
  | graph Z => exact (h.template Z).1
  | locus Z => exact (h.template Z).2

def diag (k : ℕ) := {z : RealSpace (k+k) | initial z = suffix z}

theorem diagonal (k : ℕ) : ∃ s : Finset (RPoly (k+k)), CutDomain s (diag k) (fun _ => ()) := by
  have hs : Signs (diag k) 2 := Tests.copy_eq (Copy.left k k) (Copy.right k k)
  obtain ⟨s,_,_,hi⟩ := Tests.budget hs
  exact ⟨s,CutDomain.of_signs hi (fun _ _ _ _ => rfl)⟩

variable (A : RealSpace k → Set (RealSpace n)) (w : RealSpace k → RealSpace n → ℝ)

theorem unsubstituted (h : Signs (familyGraph A w) d) :
    ∃ (N : ℕ) (Z : Templates.Family k k n N 0), Z.graph = Volumes.graph (convergence A w) (value A w) := by
  let N := k+k+n+d+3
  have hb : k+(n+1) ≤ Counts.upper 1 N := (by unfold N; omega : k+(n+1) ≤ N) |>.trans (Counts.ascend _ _)
  have hd : d ≤ Counts.upper 1 N := (by unfold N; omega : d ≤ N) |>.trans (Counts.ascend _ _)
  obtain ⟨s,hs⟩ := diagonal k
  let Z : Templates.Family k k n N 0 :=
    ⟨by unfold N; omega,A,w,Templates.of_tests hb (Tests.budget h) hd,diag k,s,hs⟩
  refine ⟨N,Z,?_⟩
  rw [Z.graph_eq]
  ext x
  have hx : initial x = Fin.init x := rfl
  have hy : suffix x 0 = x (Fin.last k) := by rw [suffix_apply]; rfl
  simp only [branchGraph,Templates.Family.relation,Z,diag,mem_ofPred_eq,initial_append,suffix_append,hx,hy,Volumes.graph]
  exact ⟨fun ⟨_,he,h⟩ => he.symm ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem Included.integrals {K : ℕ → ℕ} (h : Included (Templates.Integrals K) L) : Integrals L := by
  intro k n d A w hd
  obtain ⟨N,Z,he⟩ := unsubstituted A w hd
  have hg := h.atom (Templates.Integrals.graph Z)
  rw [he] at hg
  exact ⟨hg,hg.graph_domain⟩

theorem integral_language (K : ℕ → ℕ) (L : Assignment) : Included (Templates.Integrals K) L ↔ Primitive L :=
  ⟨fun h => h.integrals.primitive,fun h => h.integrals.include_templates K⟩

end Language

/-!
## First-order strength of the smooth moments
-/

section Claims

open SharpLN.LN SharpLN.Filtration MeasureTheory Boxes Cycles Volumes

/-- Only the regularized moments are named by this assignment. No bound
on the costs of their period presentations is contained in the assignment. -/
inductive Moments : Assignment
  | mk {k n q : ℕ} (hn : 0 < n) (p : Fin q → RPoly (k+n)) (H : RPoly q) :
      Moments (k+2) (Volumes.graph (radii k) (moment p H))
        (k+2+n+q+H.totalDegree+∑ i, (p i).totalDegree) 1

theorem moment_language (L : Assignment) : Included Moments L ↔ Primitive L := by
  constructor
  · exact fun h _ _ _ hn p H => h.atom (Moments.mk hn p H)
  · intro h
    apply of_atoms
    intro _ _ _ _ hs
    cases hs with | mk hn p H => exact h _ _ _ hn p H

theorem same_sets (K : ℕ → ℕ) (n : ℕ) (S : Set (RealSpace n)) :
    Def Moments S ↔ Def (Templates.Integrals K) S := by
  have h₁ : Included (Templates.Integrals K) Moments :=
    (integral_language K _).mpr ((moment_language _).mp (fun _ _ h => h))
  have h₂ : Included Moments (Templates.Integrals K) :=
    (moment_language _).mpr ((integral_language K _).mp (fun _ _ h => h))
  exact ⟨h₂ _ _,h₁ _ _⟩

def Claims : Prop :=
  (∀ L, Primitive L ↔ Integrals L) ∧
  (∀ K n (S : Set (RealSpace n)), Def Moments S ↔ Def (Templates.Integrals K) S) ∧
  ∀ L, Primitive L → ∀ K, Included (Templates.Integrals K) L ∧ Included (Periods Geometric K) L ∧
    Included (Periods Triangulating.Embedded K) L

theorem verified : Claims :=
  ⟨equivalent,same_sets,fun _ h K => ⟨h.integrals.include_templates K,h.integrals.include_geometric K,
    h.integrals.include_embedded K⟩⟩

end Claims

end
end SharpPeriods.Converse
