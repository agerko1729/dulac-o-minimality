module

public import SharpLN.MarginSigns
public import SharpLN.ChartOutputs
public import SharpLN.BoxFamily
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The margin conditions are outputs of a product chain

The extra real coordinate in the margin graph is independently
rescaled. All the new tests are at most quadratic in the old
ones and this coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open MvPolynomial

variable {B d : ℕ} {U : Rectangle B} {f g t s O I : U.states → ℝ}

theorem test_const (c : ℝ) : U.test d (fun _ => c) :=
  ⟨C (c : ℂ), by simp, by simp [onGraph]⟩

theorem test_add (hf : U.test d f) (hg : U.test d g) : U.test d (fun x => f x + g x) := by
  obtain ⟨P, hp, hp'⟩ := hf
  obtain ⟨Q, hq, hq'⟩ := hg
  refine ⟨P + Q, (totalDegree_add _ _).trans (max_le hp hq), fun x hx => ?_⟩
  simpa only [onGraph, eval_add, Complex.ofReal_add] using congrArg₂ (· + ·) (hp' x hx) (hq' x hx)

theorem test_sub (hf : U.test d f) (hg : U.test d g) : U.test d (fun x => f x - g x) := by
  obtain ⟨P, hp, hp'⟩ := hf
  obtain ⟨Q, hq, hq'⟩ := hg
  refine ⟨P - Q, (totalDegree_sub _ _).trans (max_le hp hq), fun x hx => ?_⟩
  simpa only [onGraph, eval_sub, Complex.ofReal_sub] using congrArg₂ (· - ·) (hp' x hx) (hq' x hx)

theorem test_sq (hf : U.test d f) : U.test (2*d) (fun x => (f x)^2) := by
  simpa only [test, two_mul, pow_two] using Output.mul hf hf

theorem test_cut (ht : U.test d t) (hs : U.test d s) (ho : U.test d O) (hi : U.test d I)
    (k : LN.Kind) (j : Fin 3) : U.test (2*d) (fun x => LN.cuts k (t x) (s x) (O x) (I x) j) := by
  have hh : d ≤ 2*d := by omega
  have ha := test_add (test_sq ht) (Output.mono ho hh)
  have hb := test_sub ha (test_sq (test_add ht hs))
  have hc := test_sub ht hs
  cases k with
  | point =>
    fin_cases j
    · exact test_sub (test_const 1) (Output.mono hs hh)
    · exact test_const 0
    · exact test_const 0
  | disc =>
    fin_cases j
    · exact hb
    · exact test_sub ha (test_sq (test_sub hs ht))
    · exact test_const 0
  | punctured =>
    fin_cases j
    · exact hb
    · exact Output.mono hc hh
    · exact test_const 0
  | annulus =>
    fin_cases j
    · exact hb
    · exact Output.mono hc hh
    · exact test_sub (test_sq hc) (test_sub (test_sq ht) (Output.mono hi hh))

end

end SharpLN.Annular.Rectangle
