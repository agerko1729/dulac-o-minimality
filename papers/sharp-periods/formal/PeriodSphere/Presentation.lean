module

public import PeriodSphere.Integral
public import PeriodSphere.Differential

@[expose] public section

/-!
# The affine generator as a period with scalar continuation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description
open Volumes (Copy)

namespace System

variable {a n q b : ℕ} (P : System a n q)

/-- The scalar extends along any slot substitution staying
in the right half-plane domain. -/
theorem continued {ι : Type*} {U : Set (RealSpace (b+(a+a)))} (l : RealSpace (b+(a+a)) → ι)
    (hU : ∀ z ∈ U, suffix z ∈ P.branch) :
    P.pairing.Continuation U l (fun z => P.period (read (suffix z))) := by
  intro y hy
  refine ⟨P.cycle ⟨_,hU _ hy⟩,fun z γ hγ => ?_⟩
  have h : ∀ i, suffix (γ i) ∈ P.branch := fun i => hU _ (hγ i).1
  have hz : suffix z ∈ P.branch := by simpa using h 1
  exact ⟨P.cycle ⟨_,hz⟩,P.travel (γ.map continuous_suffix) h _ _,P.period_eq ⟨_,hz⟩⟩

def diagonal := mapGraph P.branch id

theorem diagonal_cuts : ∃ s : Finset (RPoly ((a+a)+(a+a))), CutDomain s P.diagonal (fun _ => ()) := by
  let h := Tuple.copy (Copy.left (a+a) (a+a))
  let h' := Tuple.copy (Copy.right (a+a) (a+a))
  have hs : Described (· ∈ P.diagonal) := (P.branch_test.pull h).both (h'.eqv h)
  obtain ⟨s,_,_,hi⟩ := Cycles.Tests.budget hs.choose_spec
  exact ⟨s,CutDomain.of_signs hi (fun _ _ _ _ => rfl)⟩

def bound := P.size + (a+a) + (a+a) + 2

def presentation : Branch (a+a) (a+a) 2 P.bound 0 where
  dimension := by unfold bound; omega
  coordinates := le_rfl
  Label := Unit
  label _ := ()
  domain := P.diagonal
  tests := P.diagonal_cuts.choose
  cuts := P.diagonal_cuts.choose_spec
  slots := ∅
  subdivision := ⟨by simp,by simp⟩
  Space := Ambient n q
  pairing := P.pairing
  out := Cycles.coord
  scalar z := P.period (read (suffix z))
  continued := P.continued _ (fun _ h => h.2.symm ▸ h.1)

theorem given : Stokes.Given P.presentation := by
  have hN : P.size ≤ P.bound := by unfold bound; omega
  exact ⟨P.differential hN,(P.differential_eq hN).symm,fun _ _ => mem_univ _⟩

/-- Real and imaginary parts on the full open complex domain. -/
def graph := mapGraph P.branch (fun s i => Cycles.coord i (P.period (read s)))

theorem graph_eq : P.presentation.graph = P.graph := by
  ext z
  change (∃ c : Space a, Fin.append (initial z) c ∈ P.diagonal ∧
    suffix z = fun i => Cycles.coord i (P.period (read (suffix (Fin.append (initial z) c))))) ↔ _
  simp only [diagonal,graph,mapGraph,mem_ofPred_eq,initial_append,suffix_append,id_eq]
  exact ⟨fun ⟨_,⟨h,rfl⟩,he⟩ => ⟨h,he⟩,fun ⟨h,he⟩ => ⟨_,⟨h,rfl⟩,he⟩⟩

end System
end SharpPeriods.Sphere
