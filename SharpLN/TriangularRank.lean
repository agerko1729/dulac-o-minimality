module

public import SharpLN.Elimination
public import SharpLN.SmoothTangent
public import SharpLN.SectionPivot
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Transversality of a triangular extension

Extend a regular system by leaving the last coordinate free or
by adding one equation with nonzero derivative in that coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set SmoothSA Ordinary MvPolynomial Function
open scoped Topology

noncomputable section

variable {n r : ℕ}

def raise (p : Fin r → Pol n) (i : Fin r) : Pol (n+1) := rename Fin.castSucc (p i)

def initMap (n : ℕ) : Space (n+1) →L[ℝ] Space n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc

theorem raised (p : Fin r → Pol n) (x : Space (n+1)) :
    equations (raise p) x = equations p (Fin.init x) := by
  funext i
  simp only [equations, raise, eval_rename]
  rfl

theorem raised_apply (p : Fin r → Pol n) (x w : Space (n+1)) :
    fderiv ℝ (equations (raise p)) x w = fderiv ℝ (equations p) (Fin.init x) (Fin.init w) := by
  have he : equations (raise p) = equations p ∘ initMap n := funext (raised p)
  rw [he, fderiv_comp x ((smooth_equations p).differentiable (by simp) _)
    (initMap n).differentiableAt, (initMap n).fderiv]
  rfl

theorem raised_rank (p : Fin r → Pol n) (x : Space (n+1))
    (hr : Surjective (fderiv ℝ (equations p) (Fin.init x))) :
    Surjective (fderiv ℝ (equations (raise p)) x) := by
  intro v
  obtain ⟨w,hw⟩ := hr v
  exact ⟨Fin.snoc w 0, by rw [raised_apply, Fin.init_snoc, hw]⟩

def last (n : ℕ) : Space (n+1) := Fin.snoc 0 1

theorem last_partial (q : Family (Fin n)) (x : Space (n+1)) :
    gradient (flatten q) x (last n) = (fiber q.derivative (Fin.init x)).eval (x (Fin.last n)) := by
  let u := x (Fin.last n)
  have ht : HasDerivAt (fun t => Fin.snoc (Fin.init x) t : ℝ → Space (n+1)) (last n) u := by
    apply hasDerivAt_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [last] using hasDerivAt_id' u
    · simpa [last] using hasDerivAt_const u (Fin.init x j)
  have hh := (polynomial_deriv (flatten q) (Fin.snoc (Fin.init x) u)).comp_hasDerivAt u ht
  rw [show Fin.snoc (Fin.init x) u = x from Fin.snoc_init_self x] at hh
  have hf : HasDerivAt (fun y => (fiber q (Fin.init x)).eval y) (gradient (flatten q) x (last n)) u := by
    simpa only [Function.comp_def, flatten_eval] using hh
  rw [show fiber q.derivative (Fin.init x) = (fiber q (Fin.init x)).derivative from
    (Polynomial.derivative_map _ _).symm]
  exact hf.unique ((fiber q (Fin.init x)).hasDerivAt u)

def addRow (p : Fin r → Pol n) (q : Family (Fin n)) : Fin (r+1) → Pol (n+1) :=
  Fin.snoc (raise p) (flatten q)

theorem addRow_zero {p : Fin r → Pol n} {q : Family (Fin n)} {x : Space (n+1)} :
    equations (addRow p q) x = 0 ↔ equations p (Fin.init x) = 0 ∧ eval x (flatten q) = 0 := by
  rw [← raised p x]
  simp only [funext_iff, Pi.zero_apply, equations, addRow]
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem addRow_rank (p : Fin r → Pol n) (q : Family (Fin n)) (x : Space (n+1))
    (hr : Surjective (fderiv ℝ (equations p) (Fin.init x)))
    (hq : (fiber q.derivative (Fin.init x)).eval (x (Fin.last n)) ≠ 0) :
    Surjective (fderiv ℝ (equations (addRow p q)) x) := by
  let g := gradient (flatten q) x
  have hne : g (last n) ≠ 0 := by rwa [last_partial]
  intro y
  obtain ⟨w,hw⟩ := raised_rank p x hr (Fin.init y)
  let c := (y (Fin.last r) - g w) / g (last n)
  let u := w + c • last n
  have hu : Fin.init u = Fin.init w := by
    ext j
    simp [Fin.init, u, last]
  have he : fderiv ℝ (equations (raise p)) x u = Fin.init y := by
    rwa [raised_apply, hu, ← raised_apply]
  refine ⟨u, funext fun j => ?_⟩
  rw [deriv_equations]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [addRow, Fin.snoc_last]
    change g (w + c • last n) = _
    rw [map_add, map_smul, smul_eq_mul, show c = (y (Fin.last r) - g w) / g (last n) from rfl, div_mul_cancel₀ _ hne]
    ring
  · rw [addRow, Fin.snoc_castSucc, ← deriv_equations, he]
    rfl

end
end SharpLN.Delineation
