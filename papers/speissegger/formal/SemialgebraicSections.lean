module

public import SemialgebraicField
public import SemialgebraicSectionsQuestion
import OrdersTopology

@[expose] public section
noncomputable section

namespace Speissegger.AlgebraicSections
set_option autoImplicit false

/-- Equivalence holds on the entire parameter-coordinate product and
does not require changing the coefficients, poles or section witnesses. -/
theorem polynomial_iff_semialgebraic (L : FirstOrder.Language) [L.Structure ℝ] :
    Polynomial L ↔ SemialgebraicPolynomial L := by
  simp only [Polynomial,SemialgebraicPolynomial,Planar,SemialgebraicPlanar,
    Spherical,SemialgebraicSpherical,Orders.defined_iff_semialgebraic]

open Question Orders

private lemma chart (n : Space) : Map pure (fromChart n) := by
  let z := Map.var (X := Plane) (L := pure)
  let one := Map.const (X := Plane) (L := pure) (1 : ℝ)
  let two := Map.const (X := Plane) (L := pure) (2 : ℝ)
  let s := (one.add (z.fst.mul z.fst)).add (z.snd.mul z.snd)
  let p := (((two.mul z.fst).div s).pair ((two.mul z.snd).div s)).pair (one.sub (two.div s))
  let a := Map.const (X := Plane) (L := pure) n
  let d := two.mul (((a.fst.fst.mul p.fst.fst).add (a.fst.snd.mul p.fst.snd)).add (a.snd.mul p.snd))
  exact p.sub (((d.mul a.fst.fst).pair (d.mul a.fst.snd)).pair (d.mul a.snd))

/-- Semialgebraicity in chart coordinates also gives joint semialgebraicity
in the three ambient coordinates, with the coefficient tuple still free. -/
theorem chart_section_semialgebraic {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (n : Space) {W : Set (A × Plane)} (h : Semialgebraic W) :
    Semialgebraic {w : A × Space | w.2 ∈ CycleQuestion.sectionImage (fromChart n) W w.1} := by
  let p := Map.var (X := (A × Space) × Plane) (L := pure)
  have H : Defined pure {w : (A × Space) × Plane | (w.1.1,w.2) ∈ W ∧ fromChart n w.2 = w.1.2} :=
    ((p.fst.fst.pair p.snd).test h.defined).inter ((p.snd.map (chart n)).eq p.fst.snd)
  exact H.ex.semialgebraic

end Speissegger.AlgebraicSections
