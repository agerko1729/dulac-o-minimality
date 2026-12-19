module

public import PeriodGeometry.Regularize
public import PeriodGeometry.Flat

@[expose] public section

/-!
# Cost of a horizontal branch on a sector

The input is the equation in logarithmic coordinates, its right
continuation law, and polynomial rules for its left coefficients.
No holomorphic extension of the solution across a divisor and
no polynomial–exponential description of it are assumed.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix MvPolynomial SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

open LogChart (Output)

variable {n s l r m d B T v q h a b F D : ℕ}

namespace LogSolution

def shift (l B r T : ℕ) := l*B+r*T+1

def level (n m s l r d B T : ℕ) :=
  polarLevel n (m+l*r) s (s*r) (max d 2) (Rectified.weight B l r (shift l B r T) T)

def length (m l r s : ℕ) := polarLength (m+l*r) s (s*r)

def order (l B r T s : ℕ) := 1+s*(1+shift l B r T+r)

variable (Y : LogSolution n s l r 16) (H : ComplexSystem n m s d B 16)
  (A : Angles n s q)

/-- All entries of the horizontal matrix and the coefficient
chart use one bounded tuple. The free variables can include
the projected values and the original parameter coordinates. -/
theorem outputs (hc : Y.Coefficients H T) (hm : ∀ i, UnitSpectrum (Y.residue i)) :
    ∃ C : LogChart (n+n) (length m l r s + length m l r s) s (level n m s l r d B T) (s*r),
      (∀ j : Fin (v+(n+m)), C.Output (fun y x => A.parameters H.inner y x j) 2) ∧
      (∀ i j, C.Output (fun (_ : RealSpace v) x => Y.value (A.logPoint x) i j) (order l B r T s)) := by
  let t := shift l B r T
  obtain ⟨G,c,_,_,he⟩ := Y.realization H hc (show l*B+r*T < t by unfold t shift; omega)
  obtain ⟨A',hp,hl,hf⟩ := A.choose_frequencies hm
  have hlp : A'.logPoint = A.logPoint := by
    funext x j
    simp only [Angles.logPoint, hp, hl]
  let C := A'.logChart G.adjoin t
  unfold level length polarLength
  refine ⟨C, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Angles.parameters, Fin.append_left, liftReal] using
        (Output.free (L := C) i).mono (show 1 ≤ 2 by omega)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simpa only [Angles.parameters, Fin.append_right, Fin.append_left, hp] using
          A'.point_output G.adjoin t (v := v) a
      · have hs := A'.system_output G.adjoin t (v := v) (a.castAdd (l*r))
        refine (hs.mono (show 1 ≤ 2 by omega)).congr ?_
        intro y x _
        simp only [Angles.parameters, Fin.append_right, Rectified.adjoin, Rectified.entries,
          Fin.append_left, hp]
  · intro i j
    have ha (k : Fin r) : C.Output (fun (_ : RealSpace v) x => G.value (A'.point (liftReal x)) i k) 1 := by
      simpa only [Rectified.adjoin_value] using A'.system_output G.adjoin t (v := v) (Rectified.index m i k)
    have h := (Output.sum Finset.univ fun k _ =>
      (ha k).mul (A'.factors_output G.adjoin t hf k j)).scale c
    refine h.congr fun y x hx => ?_
    have hg := congrArg (fun X : Rect l r => X i j) (he _ A' x hx)
    simpa only [hlp, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] using hg.symm

end LogSolution

namespace SectorTests

variable (P : SectorTests v n m l h a b) (A : Angles n s q)
  (Y : LogSolution n s l r 16) (H : ComplexSystem n m s d B 16) (c : Fin r → ℂ)
  (W : Set (RealSpace a))

/-- A projected system of pairings of the original horizontal
matrix. The same cycle vector is used for every equation. -/
def horizontal : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox (n+n) s, (fun i => (eval (A.parameters H.inner y x) (P.test i)).re) ∈ W ∧
    ∀ i, eval (A.parameters H.inner y x) (P.left i) =
      ∑ j, c j * ∑ k, eval (A.parameters H.inner y x) (P.row i k) * Y.value (A.logPoint x) k j}

def horizontalFormat (n m s l r d B T F v : ℕ) :=
  format n (m+l*r) s (s*r) (max d 2) (Rectified.weight B l r (LogSolution.shift l B r T) T) F v

def horizontalDegree (s l r B T b D : ℕ) :=
  1+3*(s+s*r)+(D+2*max 1 (2*b))+2*(2*b+LogSolution.order l B r T s)

theorem horizontal_cost (hc : Y.Coefficients H T) (hm : ∀ i, UnitSpectrum (Y.residue i))
    (hw : Psi a W F D) :
    Psi v (P.horizontal A Y H c W) (horizontalFormat n m s l r d B T F v)
      (horizontalDegree s l r B T b D) := by
  obtain ⟨C, hp, hy⟩ := Y.outputs H A (v := v) hc hm
  have hpoly {p : CPoly (v+(n+m))} (hd : p.totalDegree ≤ b) :
      C.Output (fun y x => eval (A.parameters H.inner y x) p) (2*b) :=
    (Output.polynomial hp p).mono (by omega)
  let g i y x := eval (A.parameters H.inner y x) (P.test i)
  let f i y x := eval (A.parameters H.inner y x) (P.left i) -
    ∑ j, c j * ∑ k, eval (A.parameters H.inner y x) (P.row i k) * Y.value (A.logPoint x) k j
  have he i : C.Output (f i) (2*b+LogSolution.order l B r T s) := by
    have hv := Output.sum Finset.univ fun j _ =>
      (Output.sum Finset.univ fun k _ => (hpoly (P.deg_row i k)).mul (hy k j)).scale (c j)
    exact ((hpoly (P.deg_left i)).mono (Nat.le_add_right ..)).sub hv
  have hg i : C.Output (g i) (2*b) := hpoly (P.deg_test i)
  simpa only [f, g, sub_eq_zero, horizontalFormat, format, horizontalDegree, horizontal,
    LogSolution.level, LogSolution.length] using LogChart.restricted_cost he hg hw

end SectorTests

end SharpPeriods.Boxes
