module

public import SharpLN.PhaseChains
public import SharpLN.RealComplexification
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complexification of the phase tests

The imaginary rows are indexed by all coordinates, the real rows
by the complementary coordinates. Only the distinguished row is
multiplied by the chosen phase. The polynomial identities and
degree bounds hold for any complex multiplier.
-/

namespace SharpLN.Annular.Phase

open MvPolynomial

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [DecidableEq ι] {A : Product ι} {i : ι} {B m d : ℕ}
  (S : Phase A B i)

/-- The real square system on the cut, before choosing coordinates. -/
def rows (i : ι) (c : ℂ) (y : ι → ℂ) : CutVar i → ℝ
  | .inl j => ((if j = i then c else 1) * y j).im
  | .inr j => (y j.val).re

def realSystem (F : (ι → ℂ) → ι → ℂ) (c : ℂ) : (CutVar i → ℝ) → CutVar i → ℝ :=
  rows i c ∘ F ∘ S.chart true ∘ complexify

/-- Twice the real part of the scaled test gives the indicated row. -/
def weight (c : ℂ) : CutVar i → ℂ
  | .inl j => (-Complex.I * (1 / 2 : ℝ)) * (if j = i then c else 1)
  | .inr _ => (1 / 2 : ℝ)

theorem rows_eq (c : ℂ) (y : ι → ℂ) (k : CutVar i) :
    complexify (rows i c y) k =
      weight c k * y (row k) + star (weight c k * y (row k)) := by
  cases k with
  | inl j =>
    simp only [complexify_apply, rows, row, Sum.elim_inl, id_eq, weight, mul_assoc]
    generalize (if j = i then c else 1) * y j = w
    apply Complex.ext <;> simp
    ring
  | inr j =>
    simp only [complexify_apply, rows, row, Sum.elim_inr, weight]
    apply Complex.ext <;> simp
    ring

def tests (T : Tests ι m d) (c : ℂ) : Tests (CutVar i) (chainLength A m) (2 * d) where
  test k := C (weight c k) * S.pull true (T.test (row k)) +
    C (star (weight c k)) * S.pull false (T.reflect.test (row k))
  degree_le k := by
    have he (p : Bool) (Q : Tests ι m d) (a : ℂ) :
        (C a * S.pull p (Q.test (row k))).totalDegree ≤ 2 * d := by
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      have h := Q.degree_le (row k)
      exact (S.pull_degree _ _).trans (by omega)
    exact (totalDegree_add _ _).trans (max_le (he _ _ _) (he _ _ _))

/-- On real parameters the two charts are conjugate. -/
theorem chart_star (x : CutVar i → ℝ) :
    S.chart false (complexify x) = star (S.chart true (complexify x)) := by
  funext j
  have hu : star (S.U (complexify x) j) = S.U (complexify x) j := by simp [U]
  have hv : star (S.V (complexify x) j) = S.V (complexify x) j := by
    unfold V
    split
    · simp
    · split <;> simp
  have ht : star (S.turn true (complexify x) j) = S.turn false (complexify x) j := by
    unfold turn
    rw [← starRingEnd_apply, ← Complex.exp_conj, starRingEnd_apply, star_mul', hu]
    simp [signI]
  by_cases hj : j ∈ A.euler
  · simp only [Pi.star_apply, chart, ite_eq_left hj, star_mul', hv, ht]
  · simp only [Pi.star_apply, chart, ite_eq_right hj, star_add, star_mul', hu, hv]
    simp [signI]

variable [Fintype ι] {l : ℝ} (G : Chain A l m B) (T : Tests ι m d)

theorem chain_system (c : ℂ) (z : CutVar i → ℂ) (k : CutVar i) :
    (S.chain G).system (S.tests T c) z k =
      weight c k * G.system T (S.chart true z) (row k) +
      star (weight c k) * G.reflect.system T.reflect (S.chart false z) (row k) := by
  change onGraph _ (S.entries G) z = _
  have he (a : ℂ) (p : Bool) (q : Poly ι m) :
      onGraph (C a * S.pull p q) (S.entries G) z =
        a * onGraph q (copy G p).val (S.chart p z) := by
    rw [← S.pull_eval G]
    simp [onGraph]
  simp only [tests, onGraph, map_add]
  exact congrArg₂ (· + ·) (he _ _ _) (he _ _ _)

/-- Agreement on the whole real locus, including outside the counting product. -/
theorem chain_system_real (c : ℂ) :
    (S.chain G).system (S.tests T c) ∘ complexify =
      complexify ∘ S.realSystem (G.system T) c := by
  funext x k
  simp only [realSystem, Function.comp_apply, S.chain_system G T, S.chart_star x,
    Chain.reflect_system, star_star, Pi.star_apply, rows_eq, star_mul']

/-- The complexified Jacobian is nonsingular at every regular real zero. -/
theorem real_regular (c : ℂ) {x : CutVar i → ℝ} (hx : complexify x ∈ S.source.K 1)
    (hf : DifferentiableAt ℝ (S.realSystem (G.system T) c) x)
    (hz : S.realSystem (G.system T) c x = 0)
    (hr : Function.Injective (fderiv ℝ (S.realSystem (G.system T) c) x)) :
    (S.chain G).IsRegularZero (S.tests T c) (complexify x) :=
  (S.chain G).real_regular (S.tests T c) hx
    (Filter.Eventually.of_forall fun t => congrFun (S.chain_system_real G T c) t) hf hz hr

end

end SharpLN.Annular.Phase
