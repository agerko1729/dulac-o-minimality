module

public import SharpLN.PolynomialNorm
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Holomorphic chains on products of discs and annuli

Analytic input of Theorem 4.1 in `papers/sharp-ln/paper.tex`.
Use arbitrary finite coordinate labels instead of numbering the
Euler variables first. A zero inner radius represents a puncture.
No norm of a test polynomial or reciprocal of a radius is charged.

Functions have arbitrary values outside the open product. Holomorphic
means complex Fréchet differentiable at every point of that product.
-/

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

variable {ι : Type*}

/-- The outer radii at counting size one are all one. -/
structure Product (ι : Type*) where
  euler : Finset ι
  inner : ι → ℝ
  nonneg : ∀ j ∈ euler, 0 ≤ inner j
  le_one : ∀ j ∈ euler, inner j ≤ 1

/-- An inner inequality uses multiplication. This excludes the puncture
even when the corresponding radius is zero. -/
def Product.P (A : Product ι) (R : ℝ) : Set (ι → ℂ) :=
  {z | (∀ j, ‖z j‖ < R) ∧ (∀ j ∈ A.euler, A.inner j < R * ‖z j‖)}

/-- Product with weak inequalities, still omitting the punctures.
At size one an Euler coordinate with radius one is a circle. -/
def Product.K (A : Product ι) (R : ℝ) : Set (ι → ℂ) :=
  {z | (∀ j, ‖z j‖ ≤ R) ∧ (∀ j ∈ A.euler, z j ≠ 0 ∧ A.inner j ≤ R * ‖z j‖)}

theorem Product.nonzero {A : Product ι} {R : ℝ} {z : ι → ℂ} (hz : z ∈ A.P R)
    {j : ι} (hj : j ∈ A.euler) : z j ≠ 0 := by
  intro he
  have h := hz.2 j hj
  rw [he, norm_zero, mul_zero] at h
  exact (not_lt_of_ge (A.nonneg j hj)) h

theorem Product.mem_P_iff (A : Product ι) (R : ℝ) (z : ι → ℂ) :
    z ∈ A.P R ↔ (∀ j, ‖z j‖ < R) ∧
      (∀ j ∈ A.euler, z j ≠ 0 ∧ ‖(A.inner j : ℂ) / z j‖ < R) := by
  constructor
  · intro h
    refine ⟨h.1, fun j hj => ⟨Product.nonzero h hj, ?_⟩⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg j hj)]
    exact (div_lt_iff₀ (norm_pos_iff.mpr (Product.nonzero h hj))).mpr (h.2 j hj)
  · rintro ⟨ho, hi⟩
    refine ⟨ho, fun j hj => ?_⟩
    obtain ⟨he, hh⟩ := hi j hj
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg j hj)] at hh
    exact (div_lt_iff₀ (norm_pos_iff.mpr he)).mp hh

theorem Product.mem_K_iff (A : Product ι) (R : ℝ) (z : ι → ℂ) :
    z ∈ A.K R ↔ (∀ j, ‖z j‖ ≤ R) ∧
      (∀ j ∈ A.euler, z j ≠ 0 ∧ ‖(A.inner j : ℂ) / z j‖ ≤ R) := by
  constructor
  · intro h
    refine ⟨h.1, fun j hj => ⟨(h.2 j hj).1, ?_⟩⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg j hj)]
    exact (div_le_iff₀ (norm_pos_iff.mpr (h.2 j hj).1)).mpr (h.2 j hj).2
  · rintro ⟨ho, hi⟩
    refine ⟨ho, fun j hj => ?_⟩
    obtain ⟨he, hh⟩ := hi j hj
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (A.nonneg j hj)] at hh
    exact ⟨he, (div_le_iff₀ (norm_pos_iff.mpr he)).mp hh⟩

theorem Product.P_subset_K (A : Product ι) (R : ℝ) : A.P R ⊆ A.K R :=
  fun _ h => ⟨fun j => (h.1 j).le, fun j hj => ⟨Product.nonzero h hj, (h.2 j hj).le⟩⟩

theorem Product.K_subset_P {R S : ℝ} (A : Product ι) (h : R < S) :
    A.K R ⊆ A.P S := by
  intro z hz
  refine ⟨fun j => (hz.1 j).trans_lt h, fun j hj => ?_⟩
  exact (hz.2 j hj).2.trans_lt (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (hz.2 j hj).1))

theorem Product.isOpen_P [Fintype ι] (A : Product ι) (R : ℝ) : IsOpen (A.P R) := by
  simp only [Product.P, Set.ofPred_and, Set.ofPred_forall]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (continuous_const.mul (continuous_apply j).norm)

/-- Polynomial in the independent variables and chain entries. -/
abbrev Poly (ι : Type*) (m : ℕ) := MvPolynomial (ι ⊕ Fin m) ℂ

/-- Evaluate a test at the graph. -/
def onGraph {m : ℕ} (p : Poly ι m) (G : (ι → ℂ) → Fin m → ℂ) (z : ι → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z (G z)) p

/-- Ordinary or Euler derivative in the indicated coordinate. -/
def Product.D [DecidableEq ι] (A : Product ι) (j : ι) (F : (ι → ℂ) → ℂ)
    (z : ι → ℂ) : ℂ :=
  (if j ∈ A.euler then z j else 1) * deriv (fun t => F (Function.update z j t)) (z j)

/-- The input format bounds the differential polynomials, all chain
entries on the extension, dimension, chain length and inverse gap. -/
structure Chain [Fintype ι] [DecidableEq ι] (A : Product ι) (l : ℝ) (m B : ℕ) where
  format_ge : 2 ≤ B
  dim_le : Fintype.card ι ≤ B
  length_le : m ≤ B
  enlarged : 1 < l
  gap_le : 1 / (l - 1) ≤ B
  val : (ι → ℂ) → Fin m → ℂ
  rule : ι → Fin m → Poly ι m
  holomorphic : ∀ z ∈ A.P l, DifferentiableAt ℂ val z
  bounded : ∀ z ∈ A.P l, ∀ h, ‖val z h‖ ≤ B
  degree_le : ∀ j h, (rule j h).totalDegree ≤ B
  norm_le : ∀ j h, SharpLN.Polynomial.norm₁ (rule j h) ≤ B
  ode : ∀ z ∈ A.P l, ∀ j h, A.D j (fun t => val t h) z = onGraph (rule j h) val z

variable [Fintype ι] [DecidableEq ι] {A : Product ι} {l : ℝ} {m B : ℕ}

theorem Chain.onGraph_diff (G : Chain A l m B) (p : Poly ι m)
    {z : ι → ℂ} (hz : z ∈ A.P l) : DifferentiableAt ℂ (onGraph p G.val) z := by
  have hf (j : ι ⊕ Fin m) : DifferentiableAt ℂ (fun x => Sum.elim x (G.val x) j) z := by
    cases j with
    | inl i => exact differentiableAt_apply _ _
    | inr h => exact differentiableAt_pi.mp (G.holomorphic _ hz) h
  unfold onGraph
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (hf i)

/-- The square system, including the degree budget but no budget
on the sizes of the coefficients of the tests. -/
structure Tests (ι : Type*) (m d : ℕ) where
  test : ι → Poly ι m
  degree_le : ∀ j, (test j).totalDegree ≤ d

def Chain.system {d : ℕ} (G : Chain A l m B) (T : Tests ι m d)
    (z : ι → ℂ) (j : ι) : ℂ :=
  onGraph (T.test j) G.val z

theorem Chain.system_diff {d : ℕ} (G : Chain A l m B) (T : Tests ι m d)
    {z : ι → ℂ} (hz : z ∈ A.P l) :
    DifferentiableAt ℂ (G.system T) z :=
  differentiableAt_pi.mpr (fun j => G.onGraph_diff (T.test j) hz)

/-- Isolation is for the full ambient germ, including at the
boundary of the counting product. -/
def Chain.IsIsolatedZero {d : ℕ} (G : Chain A l m B) (T : Tests ι m d)
    (z : ι → ℂ) : Prop :=
  z ∈ A.K 1 ∧ G.system T z = 0 ∧ ∃ U ∈ nhds z, ∀ y ∈ U, G.system T y = 0 → y = z

/-- No lower bound on the singular values of the complex Jacobian. -/
def Chain.IsRegularZero {d : ℕ} (G : Chain A l m B) (T : Tests ι m d)
    (z : ι → ℂ) : Prop :=
  z ∈ A.K 1 ∧ G.system T z = 0 ∧ Function.Bijective (fderiv ℂ (G.system T) z)

end

end SharpLN.Annular
