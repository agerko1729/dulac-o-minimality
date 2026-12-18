module

public import SharpLN.RootBudget
public import SharpLN.RootMotion
import Mathlib.Analysis.Complex.Basic

/-!
# Specialization and real branches

On any part of the base with fixed projection tests, a complex
root has a unique local continuation. A real root stays real by
uniqueness and conjugation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Set Filter
open scoped Topology ComplexConjugate

noncomputable section

variable {σ X : Type*} [TopologicalSpace X] {d : ℕ} {v : X → σ → ℝ}
  {p : Family σ} {x : X}

def fiber (p : Family σ) (x : σ → ℝ) := p.map (MvPolynomial.eval x)

def rootsAt (p : Family σ) (v : X → σ → ℝ) (x : X) := (specialize p (v x)).roots.toFinset

theorem specialize_eq (p : Family σ) (x : σ → ℝ) :
    specialize p x = (fiber p x).map Complex.ofRealHom := by
  ext j
  simp [specialize, fiber, point]

theorem specialize_real (p : Family σ) (x : σ → ℝ) (z : ℝ) :
    (specialize p x).eval (z : ℂ) = (↑((fiber p x).eval z) : ℂ) := by
  rw [specialize_eq, eval_map]
  exact eval₂_at_apply _ _

omit [TopologicalSpace X] in
theorem conjugate {z : ℂ} (hz : z ∈ rootsAt p v x) : conj z ∈ rootsAt p v x := by
  have hn : specialize p (v x) ≠ 0 := by intro h; simp [rootsAt, h] at hz
  have he : (specialize p (v x)).map (starRingEnd ℂ) = specialize p (v x) := by
    ext i
    simp [specialize, point]
  rw [rootsAt, Multiset.mem_toFinset, mem_roots hn] at hz ⊢
  change (specialize p _).eval _ = 0
  rw [← he, eval_map, eval₂_at_apply, hz, map_zero]

theorem coeff_cont (p : Base σ) : Continuous (fun y => MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : σ → ℝ => a))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.fun_mul (continuous_apply i)

theorem eval_cont (p : Family σ) (hv : Continuous v) {f : X → ℂ} (hf : Continuous f) :
    Continuous (fun y => (specialize p (v y)).eval (f y)) := by
  simp only [specialize, eval_map, eval₂_eq_sum_range, point, RingHom.comp_apply]
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp ((coeff_cont _).comp hv)).mul (hf.pow i)

theorem real_cont (p : Family σ) (hv : Continuous v) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun y => (fiber p (v y)).eval (f y)) := by
  simp only [fiber, eval_map, eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ => ((coeff_cont _).comp hv).mul (hf.pow i)

structure Stable (p : Family σ) (v : X → σ → ℝ) : Prop where
  null : ∀ x y, specialize p (v x) = 0 ↔ specialize p (v y) = 0
  degree : ∀ x y, (specialize p (v x)).natDegree = (specialize p (v y)).natDegree
  count : ∀ x y, (rootsAt p v x).card = (rootsAt p v y).card

omit [TopologicalSpace X] in
theorem stable (h : ∀ x y, Same (survey p d) (v x) (v y)) (hd : p.natDegree ≤ d) :
    Stable p v :=
  ⟨fun x y => (h x y).null hd, fun x y => (h x y).degree hd, fun x y => (h x y).count hd⟩

theorem Stable.continues (h : Stable p v) (hv : Continuous v) (x : X) :
    Continues (rootsAt p v) x := by
  have hl : Continuous (fun y => (specialize p (v y)).leadingCoeff) := by
    have eq : (fun y => (specialize p (v y)).leadingCoeff) =
        (fun y => point (v y) (p.coeff (specialize p (v x)).natDegree)) := by
      funext y
      rw [leadingCoeff, h.degree y x]
      exact coeff_map _ _
    rw [eq]
    exact Complex.continuous_ofReal.comp ((coeff_cont _).comp hv)
  intro z hz V hV
  exact persists (p := fun y => specialize p (v y)) (x := x) hz (eval_cont p hv continuous_const).continuousAt hl.continuousAt
    (Eventually.of_forall fun y => h.degree y x) hV

theorem Stable.real (h : Stable p v) (hv : Continuous v) {t : ℝ}
    (hr : (t : ℂ) ∈ rootsAt p v x) :
    ∀ᶠ y in 𝓝 x, (closest (rootsAt p v y) t).im = 0 := by
  let f := fun y => closest (rootsAt p v y) (t : ℂ)
  have hu := h.continues hv x
  have hc := Eventually.of_forall (f := 𝓝 x) fun y => h.count y x
  have hf : Tendsto (fun y => conj (f y)) (𝓝 x) (𝓝 (t : ℂ)) := by
    simpa only [Function.comp_def, Complex.conj_ofReal] using
      (Complex.continuous_conj.tendsto _).comp (hu.follows hr)
  have he := hu.unique hc hf ((hu.bijection hc).mono (fun y hy => conjugate (hy.1 hr)))
  filter_upwards [he] with y hy
  exact Complex.conj_eq_iff_im.mp hy

end
end SharpLN.Delineation
