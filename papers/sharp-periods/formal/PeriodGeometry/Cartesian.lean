module

public import PeriodGeometry.GridSigns
public import PeriodGeometry.Components

@[expose] public section

/-!
# Adjoining Cartesian coordinates to the tests

Sector restrictions and branch selection take place before
projection. The additional source coordinates are linear real
parts of complex polynomials.
-/

noncomputable section

set_option autoImplicit false

open Set SharpLN.LN SharpPeriods.Boxes MvPolynomial

namespace SharpPeriods.Boxes.SectorTests

variable {n s l m d B v q h a b : ℕ} (Q : SectorTests v n m l h a b)
  (H : ComplexSystem n m s d B 16)

def arguments (y : RealSpace v) (z : Space n) : Space (v+(n+m)) :=
  Fin.append (liftReal y) (Fin.append z (H.value z))

def cartesian (y : RealSpace v) (z : Space n) : RealSpace (a+(n+n)) :=
  Fin.append (fun i => (eval (arguments H y z) (Q.test i)).re) (Grid.split z)

def coord (i : Fin n) : CPoly (v+(n+m)) := X ((i.castAdd m).natAdd v)

def withChart : SectorTests v n m l h (a+(n+n)) (b+1) where
  left := Q.left
  row := Q.row
  test := Fin.append Q.test (Fin.append coord (fun i => C (-Complex.I)*coord i))
  deg_left i := (Q.deg_left i).trans (by omega)
  deg_row i k := (Q.deg_row i k).trans (by omega)
  deg_test i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (Q.deg_test j).trans (by omega)
    · rw [Fin.append_right]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · simp [coord]
      · rw [Fin.append_right]
        exact (totalDegree_mul ..).trans (by simp [coord])

theorem cartesian_join (y : RealSpace v) (z : Space n) : Grid.join (Q.cartesian H y z) = z :=
  Grid.join_split _ _

theorem withChart_test (y : RealSpace v) (z : Space n) :
    (fun i => (eval (arguments H y z) (Q.withChart.test i)).re) = Q.cartesian H y z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [withChart,cartesian,Fin.append_left]
  · simp only [withChart,cartesian,Fin.append_right]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [Grid.split,coord,arguments]
    · simp only [Grid.split,Fin.append_right]
      simp [coord,arguments,Complex.mul_re]

theorem withChart_tests (A : Angles n s q) (y : RealSpace v) (x : RealSpace (n+n)) :
    Q.withChart.tests A H y x = Q.cartesian H y (A.point (liftReal x)) :=
  Q.withChart_test H y _

theorem join_tests (A : Angles n s q) (y : RealSpace v) (x : RealSpace (n+n)) :
    Grid.join (Q.withChart.tests A H y x) = A.point (liftReal x) := by
  rw [withChart_tests,cartesian_join]

end SharpPeriods.Boxes.SectorTests