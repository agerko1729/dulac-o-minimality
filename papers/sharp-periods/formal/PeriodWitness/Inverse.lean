module

public import PeriodWitness.Selection

@[expose] public section

/-!
# Uniform inverse estimates on the lifted closed polydisc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Witness

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Logic SharpPeriods.AlgebraicChart MvPolynomial

namespace SourceTerms

variable {n a j k b s r l : ℕ} {W : RealSpace k → Source n a j} {V : RealSpace k → Neighborhood n a}
  {G : RealSpace k → Gauge n a r l} {y : RealSpace k → Space (n+a)}
  {T : RealSpace k → ℝ} (h : SourceTerms b s W) (hg : GaugeTerms b s G)
  (hv : BallTerms b V) (ht : RealTerm b 0 T)

include h hg hv ht

theorem lower (hy : Coordinates b y) : Says b 15 (fun x =>
    1 ≤ T x * ‖(matrix (W x).eqs (y x)).det‖ ∧
      (∀ i t q, 1 ≤ T x * ‖eval (y x) ((G x).left i t q).den‖) ∧
      ∀ i, (W x).u (V x).center i ≠ 0 → 1 ≤ T x * ‖(W x).u (y x) i‖) := by
  have H : RealTerm b 12 T := ht.up (by decide)
  apply Says.conj ((determinant h.room h.dim hy h.eqs).lower H h.room.eight)
  apply Says.conj
  · exact Says.every fun i => Says.every fun t => Says.every fun q =>
      (((hg.left i t q).den.eval hy h.room h.dim).up (by decide)).lower H h.room.eight
  exact Says.every fun i =>
    (((h.u hv.center i).neZero h.room.two).up (by decide)).imp
      (((h.u hy i).up (by decide)).lower H h.room.eight)

theorem inverse (e : Equiv.Perm (Fin n)) :
    Says b 17 (fun x => (W x).inverse (G x) (V x) e (T x)) := by
  unfold Source.inverse
  apply Says.allComplexes (h.room.fin ((Nat.le_add_right ..).trans h.dim))
  intro m f z hz
  apply Says.allComplexes (h.room.fin h.dim)
  intro p u y hy
  have hz' := (Coordinates.of_name hz h.room.two).reindex u
  have hy' := Coordinates.of_name hy h.room.two
  have hW := h.reindex (u ∘ f)
  have hV := hv.reindex (u ∘ f)
  have hR : RealTerm b 0 (fun _ : RealSpace p => (16 : ℝ)) :=
    RealTerm.nat 16 (by have := h.room.base; omega) h.room.two
  apply Says.imp ((hz'.bounded hR h.room.eight).up (by decide))
  apply Says.imp ((hV.window hy' h.room.eight).up (by decide))
  apply Says.imp ((hW.fiber hV e hz' hy').up (by decide))
  exact hW.lower (hg.reindex (u ∘ f)) hV (ht.reindex (u ∘ f)) hy'

end SourceTerms

end SharpPeriods.Witness
