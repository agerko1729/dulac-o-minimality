module

public import PeriodGeometry.Matrices

@[expose] public section

/-!
# Projecting a sector of a logarithmic system

On the real sector, pair a polynomial row times the undoing
matrices with a fixed vector. Other polynomial outputs describe
the inverse chart, cleared denominators and sign restrictions.
The Ψ bound depends on neither the number of rows in the test
nor the constant branch vector. It uses only the spectral bound
for the residues.
-/

noncomputable section

set_option autoImplicit false

open Set MvPolynomial SharpLN.LN SharpPeriods.Exponential

namespace SharpPeriods.Boxes

variable {n m d s q B v r h a b F D : ℕ}

namespace Angles

open LogChart (Output)

variable (A : Angles n s q) (G : ComplexSystem n m s d B 8)

def parameters (y : RealSpace v) (x : RealSpace (n+n)) : Space (v+(n+m)) :=
  Fin.append (liftReal y) (Fin.append (A.point (liftReal x)) (G.value (A.point (liftReal x))))

theorem parameter_output (t : ℕ) (j : Fin (v+(n+m))) :
    (A.logChart G t).Output (fun y x => A.parameters G y x j) 2 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [parameters, Fin.append_left, liftReal] using
      (Output.free (L := A.logChart G t) i).mono (show 1 ≤ 2 by omega)
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) i
    · simpa only [parameters, Fin.append_right, Fin.append_left] using A.point_output G t (v := v) l
    · simpa only [parameters, Fin.append_right] using
        (A.system_output G t (v := v) l).mono (show 1 ≤ 2 by omega)

theorem polynomial_output (t : ℕ) {p : CPoly (v+(n+m))} (hp : p.totalDegree ≤ b) :
    (A.logChart G t).Output (fun y x => eval (A.parameters G y x) p) (2*b) :=
  (Output.polynomial (A.parameter_output G t) p).mono (by omega)

end Angles

/-- Common degree bound for the polynomial expressions used to
project a sector. The left-hand sides can select free coordinates
or absorb known nonvanishing denominators. -/
structure SectorTests (v n m r h a b : ℕ) where
  left : Fin h → CPoly (v+(n+m))
  row : Fin h → Fin r → CPoly (v+(n+m))
  test : Fin a → CPoly (v+(n+m))
  deg_left : ∀ i, (left i).totalDegree ≤ b
  deg_row : ∀ i j, (row i j).totalDegree ≤ b
  deg_test : ∀ i, (test i).totalDegree ≤ b

namespace SectorTests

variable (P : SectorTests v n m r h a b) (A : Angles n s q) (G : ComplexSystem n m s d B 8)
  (t : ℕ) (M : Fin s → Mat r) (c : Fin r → ℂ) (W : Set (RealSpace a))

/-- Use the ordered matrix product itself in the definition of the
set. The auxiliary frequencies do not occur in this description. -/
def image : Set (RealSpace v) :=
  {y | ∃ x ∈ realBox (n+n) s, (fun i => (eval (A.parameters G y x) (P.test i)).re) ∈ W ∧
    ∀ i, eval (A.parameters G y x) (P.left i) =
      A.pairing t M (fun u z j => eval (A.parameters G u z) (P.row i j)) c y x}

def format (n m s q d B F v : ℕ) :=
  let l := polarLength m s q
  max (max (polarLevel n m s q d B) (n+n+(l+l)+2)) (F+(n+n)+(l+l)) + (s+q) + v

def degree (s q r t b D : ℕ) := 1 + 3*(s+q) + (D+2*max 1 (2*b)) + 2*(2*b+s*(1+t+r))

theorem cost_of_matches (hf : A.Matches M) (hw : Psi a W F D) :
    Psi v (P.image A G t M c W) (format n m s q d B F v) (degree s q r t b D) := by
  let g i y x := eval (A.parameters G y x) (P.test i)
  let f i y x := eval (A.parameters G y x) (P.left i) -
    A.pairing t M (fun u z j => eval (A.parameters G u z) (P.row i j)) c y x
  have hg i : (A.logChart G t).Output (g i) (2*b) := A.polynomial_output G t (P.deg_test i)
  have he i : (A.logChart G t).Output (f i) (2*b+s*(1+t+r)) := by
    have hr := A.pairing_output G t hf (fun j => A.polynomial_output G t (P.deg_row i j)) c
    exact ((A.polynomial_output G t (P.deg_left i)).mono (Nat.le_add_right ..)).sub hr
  simpa only [f, g, sub_eq_zero, format, degree, polarLength, image] using
    LogChart.restricted_cost he hg hw

/-- Spectrum alone suffices. Selecting frequencies costs at most
`s*r` slots, independent of the residues and all branch constants. -/
theorem cost (hf : ∀ i, UnitSpectrum (M i)) (hw : Psi a W F D) :
    Psi v (P.image A G t M c W) (format n m s (s*r) d B F v) (degree s (s*r) r t b D) := by
  obtain ⟨A', hp, hl, hr⟩ := A.choose_frequencies hf
  have he : P.image A' G t M c W = P.image A G t M c W := by
    have hu : A'.undo t M = A.undo t M := by
      funext x i
      simp only [Angles.undo, hp, hl, Angles.radial]
    simp only [image, Angles.parameters, Angles.pairing, Angles.factors, hp, hu]
  rw [← he]
  exact P.cost_of_matches A' G t M c W hr hw

end SectorTests

end SharpPeriods.Boxes
