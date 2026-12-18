module

public import SharpLN.GradientBounds
public import SharpLN.MorseLevel
public import SharpLN.PolyLevels
public import SharpLN.PolynomialNorm
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Real-valued polynomial outputs on a complex chain

The auxiliary states can be complex on the real locus. Only the
outputs used in the sign conditions have to be real there.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

open Morse MvPolynomial Set

noncomputable section

variable {n m B d e : ℕ} {l : ℝ} {A : Product (Fin n)}

/-- Degree bound for a real test on the chain graph. -/
def Output (G : Chain A l m B) (U : Set (R n)) (d : ℕ) (f : R n → ℝ) : Prop :=
  ∃ H : Poly (Fin n) m, H.totalDegree ≤ d ∧
    ∀ x ∈ U, onGraph H G.val (complexify x) = (f x : ℂ)

namespace Output

variable {G : Chain A l m B} {U : Set (R n)} {f g : R n → ℝ}

theorem mono (h : Output G U d f) (he : d ≤ e) : Output G U e f := by
  obtain ⟨H, hd, heq⟩ := h
  exact ⟨H, hd.trans he, heq⟩

theorem coordinate (i : Fin n) : Output G U 1 (fun x => x i) :=
  ⟨X (.inl i), by simp, by intro x _; simp [onGraph, complexify]⟩

theorem compose {σ : Type*} {v : R n → σ → ℝ}
    (hv : ∀ j, Output G U e (fun x => v x j)) (p : MvPolynomial σ ℝ) (hd : p.totalDegree ≤ d) :
    Output G U (d * e) (fun x => eval (v x) p) := by
  choose H hb he using hv
  let q := MvPolynomial.map Complex.ofRealHom p
  have hq : q.totalDegree ≤ d := (Finset.sup_mono (support_map_subset Complex.ofRealHom p)).trans hd
  refine ⟨eval₂ C H q, (SharpLN.Polynomial.degree_subst q H hb).trans (Nat.mul_le_mul_right _ hq), ?_⟩
  intro x hx
  let y := Sum.elim (complexify x) (G.val (complexify x))
  have hy : (fun j => eval y (H j)) = Complex.ofRealHom ∘ v x := funext fun j => he j x hx
  have hc : (eval y).comp C = RingHom.id ℂ := by ext c; simp
  change eval y (eval₂ C H q) = Complex.ofRealHom (eval (v x) p)
  rw [eval_eval₂, hc, hy]
  exact (MvPolynomial.map_eval Complex.ofRealHom _ _).symm

theorem polynomial (p : MvPolynomial (Fin n) ℝ) (hd : p.totalDegree ≤ d) :
    Output G U d (fun x => eval x p) := by
  simpa only [mul_one] using compose (G := G) (U := U) (v := fun x => x) coordinate p hd

theorem mul (hf : Output G U d f) (hg : Output G U e g) :
    Output G U (d+e) (fun x => f x * g x) := by
  obtain ⟨H, hd, h⟩ := hf
  obtain ⟨K, he, k⟩ := hg
  refine ⟨H*K, (totalDegree_mul _ _).trans (Nat.add_le_add hd he), fun x hx => ?_⟩
  simp only [onGraph, eval_mul, Complex.ofReal_mul]
  exact congrArg₂ (· * ·) (h x hx) (k x hx)

theorem tilted (hf : Output G U d f) (hg : Output G U d g) (t : ℝ) :
    Output G U d (tilt f g t) := by
  obtain ⟨H, hd, h⟩ := hf
  obtain ⟨K, he, k⟩ := hg
  have hb : (H - C (t : ℂ) * K).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le hd ((totalDegree_mul _ _).trans (by simpa using he)))
  refine ⟨(H - C (t : ℂ) * K) * C (((t ^ 2)⁻¹ : ℝ) : ℂ),
    (totalDegree_mul _ _).trans (by simpa using hb), fun x hx => ?_⟩
  simp only [onGraph, tilt, eval_sub, eval_mul, eval_C, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_sub]
  unfold onGraph at h k
  rw [h x hx, k x hx]

end Output
end
end SharpLN.Annular
