module

public import PeriodBoxes
public import SharpLN.AnalyticMirror
import SharpLN.AnnularSlice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Holomorphic extensions of real and imaginary parts

Reflect the arguments as well as the values. This preserves
holomorphy on the enlarged polydisc and commutes with each of the
mixed derivatives, even at a zero of an Euler coordinate.
-/

set_option autoImplicit false

noncomputable section

open Set MvPolynomial SharpLN SharpLN.LN SharpLN.Polynomial

namespace SharpPeriods.Boxes

variable {n m s : ℕ} {z : Space n} {R : ℝ}

abbrev CPoly (n : ℕ) := MvPolynomial (Fin n) ℂ

def mixed (s : ℕ) (f : Space n → ℂ) (z : Space n) (j : Fin n) : ℂ :=
  (if j.val < s then z j else 1) * deriv (fun t => f (Function.update z j t)) (z j)

theorem polydisc_star (h : z ∈ polydisc n R) : star z ∈ polydisc n R :=
  fun j => by simpa only [Pi.star_apply, norm_star] using h j

namespace Reflection

variable {f : Space n → ℂ}

def part (a : ℂ) (f : Space n → ℂ) (z : Space n) : ℂ :=
  a * f z + star (a * f (star z))

theorem part_star (a : ℂ) (f : Space n → ℂ) (z : Space n) :
    star (part a f (star z)) = part a f z := by
  simp only [part, star_add, star_star, add_comm]

theorem part_analytic (a : ℂ) (h : AnalyticAt ℂ f z) (h' : AnalyticAt ℂ f (star z)) :
    AnalyticAt ℂ (part a f) z :=
  (analyticAt_const.mul h).add (analytic_mirror (analyticAt_const.mul h'))

theorem part_bound {a : ℂ} (ha : ‖a‖ = 1/2) {B : ℝ} (h : ‖f z‖ ≤ B) (h' : ‖f (star z)‖ ≤ B) :
    ‖part a f z‖ ≤ B := by
  refine (norm_add_le ..).trans ?_
  rw [norm_star, norm_mul, norm_mul, ha]
  linarith

theorem part_mixed (a : ℂ) (h : AnalyticAt ℂ f z) (h' : AnalyticAt ℂ f (star z)) (j : Fin n) :
    mixed s (part a f) z j = part a (fun w => mixed s f w j) z := by
  have hu := (Annular.coordinate_diff h.differentiableAt j).hasDerivAt.const_mul a
  have hv := ((Annular.coordinate_diff h'.differentiableAt j).hasDerivAt.const_mul a).conj_conj
  simp only [Function.comp_def, starRingEnd_apply, Pi.star_apply, star_star, ← star_update] at hv
  have he := (HasDerivAt.add hu hv).deriv
  change deriv (fun t => part a f (Function.update z j t)) (z j) = _ at he
  unfold mixed
  rw [he]
  by_cases hj : j.val < s <;> simp only [hj, ↓reduceIte, part, Pi.star_apply, star_mul', star_star,
    one_mul]
  ring

def reScale : ℂ := 1/2
def imScale : ℂ := -Complex.I/2

@[simp] theorem re_norm : ‖reScale‖ = 1/2 := by simp [reScale]
@[simp] theorem im_norm : ‖imScale‖ = 1/2 := by simp [imScale]

def split (g : Space n → Space m) (z : Space n) : Space (m+m) :=
  Fin.append (fun i => part reScale (fun w => g w i) z)
    (fun i => part imScale (fun w => g w i) z)

theorem split_star (g : Space n → Space m) (z : Space n) :
    star (split g (star z)) = split g z := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.star_apply, split, Fin.append_left, Fin.append_right, part_star]

theorem join_split (g : Space n → Space m) (z : Space n) (i : Fin m) :
    split g z (i.castAdd m) + Complex.I * split g z (i.natAdd m) = g z i := by
  simp only [split, Fin.append_left, Fin.append_right, part, reScale, imScale, star_mul',
    star_div₀, star_one, star_neg, Complex.star_def, Complex.conj_I, map_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem star_real (x : RealSpace n) : star (liftReal x) = liftReal x := by
  funext i
  simp [liftReal]

theorem split_real (g : Space n → Space m) (x : RealSpace n) (i : Fin (m+m)) :
    (split g (liftReal x) i).im = 0 := by
  have h := congrArg (fun w : Space (m+m) => (w i).im) (split_star g (liftReal x))
  simp only [star_real, Pi.star_apply, Complex.star_def, Complex.conj_im] at h
  linarith

theorem split_re (g : Space n → Space m) (x : RealSpace n) (i : Fin m) :
    (split g (liftReal x) (i.castAdd m)).re = (g (liftReal x) i).re := by
  simpa [Complex.mul_re, split_real] using congrArg Complex.re (join_split g (liftReal x) i)

theorem split_im (g : Space n → Space m) (x : RealSpace n) (i : Fin m) :
    (split g (liftReal x) (i.natAdd m)).re = (g (liftReal x) i).im := by
  simpa [Complex.mul_im, split_real] using congrArg Complex.im (join_split g (liftReal x) i)

/-- Reflect the coefficients in the second copy of the rule. -/
def partRule (a : ℂ) (p : CPoly n) : CPoly n := C a * p + map (starRingEnd ℂ) (C a * p)

theorem partRule_degree (a : ℂ) (p : CPoly n) : (partRule a p).totalDegree ≤ p.totalDegree := by
  have h : (C a * p).totalDegree ≤ p.totalDegree := by simpa using totalDegree_mul (C a) p
  refine (totalDegree_add ..).trans (max_le h ?_)
  rw [totalDegree, support_map_of_injective _ (starRingEnd ℂ).injective]
  exact h

theorem partRule_norm {a : ℂ} (ha : ‖a‖ = 1/2) (p : CPoly n) : norm₁ (partRule a p) ≤ norm₁ p := by
  have hm (q : CPoly n) : norm₁ (map (starRingEnd ℂ) q) = norm₁ q := by
    simp [norm₁, support_map_of_injective _ (starRingEnd ℂ).injective, coeff_map]
  have h := norm₁_mul_le (C a) p
  rw [norm₁_C, ha] at h
  refine (norm₁_add_le ..).trans ?_
  rw [hm]
  linarith

theorem partRule_eval (a : ℂ) (p : CPoly (n+(m+m))) (g : Space n → Space m) (z : Space n) :
    eval (Fin.append z (split g z)) (partRule a p) =
      part a (fun w => eval (Fin.append w (split g w)) p) z := by
  have he : (starRingEnd ℂ) ∘ Fin.append (star z) (split g (star z)) =
      Fin.append z (split g z) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simpa only [Function.comp_apply, Fin.append_right, starRingEnd_apply, Pi.star_apply] using
        congrFun (split_star g z) j
  have hg := map_eval (starRingEnd ℂ) (Fin.append (star z) (split g (star z))) (C a * p)
  rw [he] at hg
  simp only [partRule, part, eval_add, ← hg, eval_mul, eval_C, starRingEnd_apply]

end Reflection

end SharpPeriods.Boxes
