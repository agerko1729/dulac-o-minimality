module

public import PeriodSphere.Coefficients

@[expose] public section

/-!
# The sphere presentation in the general period language
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Sphere

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport
open scoped Classical Topology

open Volumes (Signs)

namespace System

variable {a n q N : ℕ} (P : System a n q)

theorem lower_regular (N : ℕ) :
    Triangulating.Regular (sourceFrame (n := n) (q := q)) univ (Triangulating.boundaryOn P.bundle)
      (fun _ => (0 : Form n.pred (width n q) ℂ)) N := by
  refine ⟨fun _ _ => continuousOn_const,fun i => ⟨∅,?_,fun _ _ _ h => h.2.elim⟩⟩
  have he {r t : ℕ} (f : RealSpace r → RealSpace t) : mapGraph ∅ f = ∅ := by
    ext x; simp [mapGraph]
  rw [he]
  exact ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩

/-- A presentation in the general language of semialgebraic differential
forms. Only the choice of the cycle uses the right half-plane restriction. -/
def differential (hN : P.size ≤ N) : Stokes.Differential (a+a) (Ambient n q) N where
  bundle := P.bundle
  ambient := width n q
  dimension := n
  size := by unfold size at hN; omega
  degree := by unfold size at hN; omega
  frame := sourceFrame
  locus := P.system_signs.choose_spec.mono (by unfold size at hN; omega)
  boundary := P.boundary_signs N
  valid := univ
  guard := ⟨∅,fun _ _ _ => Iff.rfl,by simp,by simp⟩
  closed _ _ := isClosed_empty
  top := P.topForm
  lower := fun _ => 0
  regular := P.top_regular hN
  relative _ := P.lower_regular N
  identities s _ := by
    simp only [topForm_append]
    exact P.closed_pair s

theorem differential_eq (hN : P.size ≤ N) : (P.differential hN).pairing = P.pairing := by
  have he : (P.differential hN).pairing.value = P.pairing.value := by
    funext s
    apply (P.unique_pairing s).unique _ (P.evaluates s)
    have h := (P.differential hN).evaluates (t := s) (mem_univ _)
    change Evaluates ∅ (incl (P.bundle.locus s)) (fun x => P.topForm (Fin.append s x)) 0 _ at h
    simpa only [topForm_append] using h
  exact congrArg (fun v => Pairing.mk P.bundle n v) he

end System
end SharpPeriods.Sphere
