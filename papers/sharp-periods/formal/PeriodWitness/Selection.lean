module

public import PeriodWitness.Point

@[expose] public section

/-!
# Polynomial inverse selection expressed on the full polydisc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart

namespace SourceTerms

variable {n a j k b s : ℕ} {W : RealSpace k → Source n a j} {V : RealSpace k → Neighborhood n a}
  {y : RealSpace k → Space (n+a)} {z : RealSpace k → Space n}
  (h : SourceTerms b s W) (hv : BallTerms b V) (e : Equiv.Perm (Fin n))

include h hv

theorem target (hz : Coordinates b z) (i : Fin (n+a)) :
    Term b 8 (fun x => (W x).target (V x) e (z x) i) := by
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp only [Source.target,Fin.append_left]
    exact (h.u hv.center t).add ((hv.scale.term.mul (hz (e t)) h.room.eight).up (by decide)) h.room.eight
  · simp only [Source.target,Fin.append_right,Pi.zero_apply]
    exact Term.zero h.room.two

theorem fiber (hz : Coordinates b z) (hy : Coordinates b y) :
    Says b 9 (fun x => evaluate (W x).eqs (y x) = (W x).target (V x) e (z x)) :=
  Says.funEq fun i => ((h.equation hy i).up (by decide)).eq (h.target hv e hz i) h.room.two

theorem selects (u : Fin (n+1)) : Says b 12 (fun x => (W x).selects (V x) e u) := by
  have hc := h.room.fin h.dim
  unfold Source.selects
  apply Says.conj ((h.part hv.center hv).up (by decide))
  apply Says.conj ((hv.radius.pos h.room.two).up (by decide))
  apply Says.conj ((hv.scale.pos h.room.two).up (by decide))
  apply Says.conj
  · exact Says.every fun i => (Says.fixed _).equiv (((h.u hv.center i).isZero h.room.two).up (by decide))
  apply Says.conj
  · apply Says.allComplexes hc
    intro m r v hv'
    have ht := Coordinates.of_name hv' h.room.two
    have hr := hv.reindex r
    exact ((hr.window ht h.room.eight).imp (hr.domain ht h.room.eight)).up (by decide)
  apply Says.conj
  · apply Says.allComplexes hc
    intro m r v hv'
    have ht := Coordinates.of_name hv' h.room.two
    have hr := h.reindex r
    have hs := hv.reindex r
    apply Says.imp ((hs.window ht h.room.eight).up (by decide))
    exact Says.every fun i =>
      (((hr.u hs.center i).neZero h.room.two).imp ((hr.u ht i).neZero h.room.two)).up (by decide)
  apply Says.allComplexes (h.room.fin ((Nat.le_add_right ..).trans h.dim))
  intro m r v hv'
  have ht := Coordinates.of_name hv' h.room.two
  have hR : RealTerm b 0 (fun _ : RealSpace m => (32 : ℝ)) :=
    RealTerm.nat 32 (by have := h.room.base; omega) h.room.two
  apply Says.imp ((Says.disc ht hR h.room.eight).up (by decide))
  apply Says.uniqueComplexes h.room.two hc
  intro p f w hw
  have hw' := Coordinates.of_name hw h.room.two
  have hV := hv.reindex (f ∘ r)
  exact ((hV.window hw' h.room.eight).up (by decide)).conj
    ((h.reindex (f ∘ r)).fiber hV e (ht.reindex f) hw')

end SourceTerms

end SharpPeriods.Witness
