module

public import PeriodSphere.Tests
public import PeriodSphere.Form
public import PeriodStokes.Pairing
public import PeriodCycles.Continuation

@[expose] public section

/-!
# Integration of the closed form on ordinary singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Stokes.Description
open Volumes (Signs Copy)

def standard (m : ℕ) : Triangulating.Frame (RealSpace m) m := ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩

namespace System

variable {a n q : ℕ} (P : System a n q)

def sourceFrame := standard (arity n q + arity n q)

theorem system_signs : ∃ d, Signs ((sourceFrame (n := n) (q := q)).incidence P.bundle.locus) d := by
  have h := P.described (Tuple.copy (Copy.left (a+a) (arity n q + arity n q)))
    (Tuple.copy (Copy.right (a+a) (arity n q + arity n q)))
  refine h.of_iff (fun z => ?_)
  constructor
  · exact fun hz => ⟨_,hz,rfl⟩
  rintro ⟨y,hy,he⟩
  change y = suffix z at he
  subst y
  exact hy

theorem boundary_signs (d : ℕ) : Signs ((sourceFrame (n := n) (q := q)).incidence P.bundle.boundary) d := by
  have he : (sourceFrame (n := n) (q := q)).incidence P.bundle.boundary = ∅ := by
    ext z; simp [Triangulating.Frame.incidence,bundle]
  rw [he]
  exact ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

theorem closed_pair (s : Space a) : Stokes.ClosedPair ∅ (incl (P.bundle.locus s)) (P.omega s) 0 := by
  refine ⟨fun _ => ((P.omega_smooth s).of_le le_top).contDiffAt,fun _ _ hx => hx.elim,?_,?_⟩
  · have he : range (incl (P.bundle.locus s)) = P.bundle.locus s := Subtype.range_val
    rw [he]
    exact P.omega_closed s
  rw [image_empty]
  exact Stokes.Agrees.of_eqOn (fun _ hx => hx.elim)

theorem unique_pairing (s : Space a) :
    ∃! L, Evaluates ∅ (incl (P.bundle.locus s)) (P.omega s) 0 L := by
  obtain ⟨d,hd⟩ := P.system_signs
  have hh := Stokes.integration_pairing (B := P.bundle) (F := sourceFrame (n := n) (q := q))
    (t := s) (ω := P.omega s) (η := 0) hd (P.boundary_signs d) isClosed_empty (P.closed_pair s)
  exact hh

def pairing : Pairing (a+a) (Ambient n q) where
  bundle := P.bundle
  dimension := n
  value s := (P.unique_pairing s).choose

theorem evaluates (s : Space a) :
    Evaluates ∅ (incl (P.bundle.locus s)) (P.omega s) 0 (P.pairing.value s) :=
  (P.unique_pairing s).choose_spec.1

def cycle (s : P.branch) := P.lift.classAt s (signedClass n)

theorem travel {s t : Space a} (γ : Path s t) (hγ : ∀ i, γ i ∈ P.branch)
    (hs : s ∈ P.branch) (ht : t ∈ P.branch) :
    P.bundle.Travels γ (singular n) (P.cycle ⟨s,hs⟩) (P.cycle ⟨t,ht⟩) :=
  P.lift.transport γ hγ hs ht _

end System
end SharpPeriods.Sphere
