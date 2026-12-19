module

public import SharpLN.AnnularProduct
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

@[expose] public section

/-!
# Smoothness from the LN rules

On the open extension, division by the Euler coordinate recovers
the ordinary partials. This gives a continuous derivative and
bootstraps to arbitrary finite orders. No bound on the derivative
near a puncture enters the argument.
-/

namespace SharpLN.Annular

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B d : ℕ}

omit [DecidableEq ι] in
private theorem onGraph_contDiff {n : ℕ} {g : (ι → ℂ) → Fin m → ℂ} {x : ι → ℂ}
    (hg : ContDiffAt ℂ n g x) (p : Poly ι m) : ContDiffAt ℂ n (onGraph p g) x := by
  have h (j : ι ⊕ Fin m) : ContDiffAt ℂ n (fun y => Sum.elim y (g y) j) x := by
    cases j with
    | inl i => exact contDiffAt_pi.mp contDiffAt_id i
    | inr k => exact contDiffAt_pi.mp hg k
  unfold onGraph
  induction p using MvPolynomial.induction_on with
  | C a => simp [contDiffAt_const]
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)

variable (G : Chain A l m B)

def Chain.entryDeriv (k : Fin m) (x : ι → ℂ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ j, (onGraph (G.rule j k) G.val x / (if j ∈ A.euler then x j else 1)) •
    ContinuousLinearMap.proj j

theorem Chain.hasFDerivAt_entry (k : Fin m) {x : ι → ℂ} (hx : x ∈ A.P l) :
    HasFDerivAt (fun y => G.val y k) (G.entryDeriv k x) x := by
  have h := (differentiableAt_pi.mp (G.holomorphic _ hx) k).hasFDerivAt
  let D := fderiv ℂ (fun y => G.val y k) x
  have he (j : ι) : D (Pi.single j 1) =
      onGraph (G.rule j k) G.val x / (if j ∈ A.euler then x j else 1) := by
    have hz : (if j ∈ A.euler then x j else 1) ≠ 0 := by
      split
      · exact Product.nonzero hx ‹_›
      · exact one_ne_zero
    have hv : HasFDerivAt (fun y => G.val y k) D (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      exact h
    have ha := (hv.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))).deriv
    rw [eq_div_iff hz, mul_comm, ← ha]
    exact G.ode _ hx j k
  have hd : D = G.entryDeriv k x := by
    ext v
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    simp only [Chain.entryDeriv, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← he, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rwa [← hd]

theorem Chain.contDiffAt (n : ℕ) {x : ι → ℂ} (hx : x ∈ A.P l) : ContDiffAt ℂ n G.val x := by
  have hu := (A.isOpen_P l).mem_nhds hx
  induction n with
  | zero =>
    exact contDiffAt_zero.mpr ⟨A.P l, hu,
      fun y hy => (G.holomorphic y hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    apply contDiffAt_pi.mpr
    intro k
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨G.entryDeriv k, ⟨A.P l, hu, fun y hy => G.hasFDerivAt_entry k hy⟩, ?_⟩
    unfold Chain.entryDeriv
    apply ContDiffAt.sum
    intro j _
    apply ContDiffAt.fun_smul _ contDiffAt_const
    have h := onGraph_contDiff ih (G.rule j k)
    by_cases hj : j ∈ A.euler
    · simp only [ite_eq_left hj]
      exact h.div (contDiffAt_pi.mp contDiffAt_id j) (Product.nonzero hx hj)
    · simpa only [ite_eq_right hj, div_one] using h

theorem Chain.system_contDiffAt (T : Tests ι m d) (n : ℕ) {x : ι → ℂ} (hx : x ∈ A.P l) :
    ContDiffAt ℂ n (G.system T) x :=
  contDiffAt_pi.mpr fun j => onGraph_contDiff (G.contDiffAt n hx) (T.test j)

theorem Chain.system_strict (T : Tests ι m d) {x : ι → ℂ} (hx : x ∈ A.P l) :
    HasStrictFDerivAt (G.system T) (fderiv ℂ (G.system T) x) x :=
  (G.system_contDiffAt T 1 hx).hasStrictFDerivAt one_ne_zero

end

end SharpLN.Annular
