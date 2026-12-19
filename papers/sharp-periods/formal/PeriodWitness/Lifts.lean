module

public import PeriodWitness.Point

@[expose] public section

/-!
# The neighborhood of a lift in bounded coordinates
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

theorem coordinate (hy : Coordinates b y) (i : Fin n) :
    Term b 9 (fun x => (W x).coordinate (V x) e (y x) i) :=
  ((h.u hy (e.symm i)).sub (h.u hv.center (e.symm i)) h.room.eight).div
    (hv.scale.term.up (by decide)) h.room.eight

theorem inner (hy : Coordinates b y) :
    Says b 11 (fun x => (W x).coordinate (V x) e (y x) ∈ polydisc n (1/2)) := by
  have h₂ : RealTerm b 8 (fun _ : RealSpace k => (2 : ℝ)) :=
    RealTerm.nat 2 (by have := h.room.base; omega) h.room.two
  have hw := (RealTerm.one h.room.two).div h₂ h.room.eight
  exact Says.disc (h.coordinate hv e hy) hw h.room.eight

theorem coversAt (hy : Coordinates b y) {T : RealSpace k → ℝ} (ht : RealTerm b 0 T) :
    Says b 12 (fun x => (W x).coversAt (V x) e (T x) (y x)) := by
  unfold Source.coversAt
  apply Says.allComplexes (h.room.fin h.dim)
  intro m r v hu
  have hu' := Coordinates.of_name hu h.room.two
  have hR := (RealTerm.one h.room.two).div (ht.reindex r) h.room.eight
  have hW := h.reindex r
  have hV := hv.reindex r
  apply Says.imp ((Says.ball (hu'.up 1) ((hy.reindex r).up 1) hR h.room.eight).up (by decide))
  apply Says.imp ((hW.rawGood hu').up (by decide))
  exact ((hV.window hu' h.room.eight).up (by decide)).conj (hW.inner hV e hu')

end SourceTerms

end SharpPeriods.Witness
