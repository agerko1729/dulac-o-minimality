module

public import SharpLN.LogNoetherian
public import SharpLN.RationalZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# An original-format family with unbounded annular modulus

The coefficient and supremum costs of the chain `a/z` are bounded
even on the doubled annulus. This example also tests the distinction
between the extended domain of the chain and the original real domain
of the graph.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.LN

noncomputable section

/-- Inner radius `a`, outer radius one. -/
def roundAnnulus (a : ℝ) : Cell 1 :=
  .snoc .nil (.annulus (fun _ => a) (fun _ => 1))

def reciprocal (a : ℝ) (z : Space 1) : ℂ := (a : ℂ) / z 0

theorem roundAnnulus_realDomain (a : ℝ) (ha : 0 < a) (x : RealSpace 1) :
    x ∈ (roundAnnulus a).realDomain ↔ a < x 0 ∧ x 0 < 1 := by
  change (Fin.init x ∈ Set.univ ∧
    (‖(a : ℂ)‖ < ‖(x 0 : ℂ)‖ ∧ ‖(x 0 : ℂ)‖ < ‖(1 : ℂ)‖) ∧ 0 < x 0) ↔ _
  simp only [Set.mem_univ, true_and, Complex.norm_real, norm_one, Real.norm_eq_abs, abs_of_pos ha]
  constructor
  · rintro ⟨h, hx⟩
    rwa [abs_of_pos hx] at h
  · intro h
    have hx := ha.trans h.1
    exact ⟨by simpa [abs_of_pos hx] using h, hx⟩

theorem doubled_domain (a : ℝ) (ha : 0 < a) (z : Space 1) :
    z ∈ ((roundAnnulus a).extend (1/2)).domain ↔ a/2 < ‖z 0‖ ∧ ‖z 0‖ < 2 := by
  change (Fin.init z ∈ Set.univ ∧
    ‖((1/2 : ℝ) : ℂ) * (a : ℂ)‖ < ‖z 0‖ ∧ ‖z 0‖ < ‖(1 : ℂ) / (1/2 : ℝ)‖) ↔ _
  simp only [Set.mem_univ, true_and, norm_mul, norm_div, Complex.norm_real, norm_one,
    Real.norm_eq_abs, abs_of_pos ha]
  norm_num [div_eq_mul_inv, mul_comm]

theorem doubled_budget (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    ((roundAnnulus a).extend (1/2)).budget 5 := by
  have inner_eq : ‖((1/2 : ℝ) : ℂ) * (a : ℂ)‖ = a/2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha]
    norm_num [div_eq_mul_inv, mul_comm]
  have outer_eq : ‖(1 : ℂ) / (1/2 : ℝ)‖ = 2 := by
    rw [norm_div, Complex.norm_real, norm_one]
    norm_num
  refine ⟨?_, 1, 3, le_rfl, ?_, le_rfl⟩
  · intro z _
    change 0 < ‖((1/2 : ℝ) : ℂ) * (a : ℂ)‖ ∧
      ‖((1/2 : ℝ) : ℂ) * (a : ℂ)‖ < ‖(1 : ℂ) / (1/2 : ℝ)‖
    rw [inner_eq, outer_eq]
    constructor <;> linarith
  · refine ⟨1, 2, ?_, ?_, le_rfl⟩
    · intro z _
      change ‖((1/2 : ℝ) : ℂ) * (a : ℂ)‖ ≤ (1 : ℕ)
      rw [inner_eq, Nat.cast_one]
      linarith
    · intro z _
      change ‖(1 : ℂ) / (1/2 : ℝ)‖ ≤ (2 : ℕ)
      rw [outer_eq, Nat.cast_ofNat]

/-- One state suffices. The Euler rule is the negative of that state. -/
def reciprocalChain (a : ℝ) (ha : 0 < a) : Chain ((roundAnnulus a).extend (1/2)) 1 where
  value z _ := reciprocal a z
  rule _ _ := -MvPolynomial.X 0
  supBound := 2
  sup_nonneg := by norm_num
  bounded z hz _ :=
    (RationalZeros.reciprocal_euler a 2 ha (by norm_num) ((doubled_domain a ha z).mp hz).1).1.le
  analytic z hz _ := by
    have hpos : 0 < ‖z 0‖ := by linarith [((doubled_domain a ha z).mp hz).1]
    let L : Space 1 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
    exact analyticAt_const.div (L.analyticAt z) (norm_pos_iff.mp hpos)
  eqn z hz i j := by
    obtain ⟨_, hd, he⟩ :=
      RationalZeros.reciprocal_euler a 2 ha (by norm_num) ((doubled_domain a ha z).mp hz).1
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    have hframe : ((roundAnnulus a).extend (1/2)).frame z 0 = z 0 := by
      rfl
    simp only [hframe, reciprocal, Function.update_self, hd.deriv,
      map_neg, MvPolynomial.eval_X]
    exact he

/-- The graph charge from (18)–(19) and §6 is at most 15 for
*every* inner radius strictly between zero and one. -/
theorem reciprocal_graph_budget (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    GraphBudget (roundAnnulus a) (1/2) (reciprocal a) 15 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, 5, 13,
    doubled_budget a ha ha', ?_, by norm_num⟩
  · refine ⟨True.intro, fun z _ => ?_⟩
    change 0 < ‖(a : ℂ)‖ ∧ ‖(a : ℂ)‖ < ‖(1 : ℂ)‖
    simpa [Real.norm_eq_abs, abs_of_pos ha] using And.intro ha ha'
  · refine ⟨True.intro, fun z _ => ?_⟩
    change (((1/2 : ℝ) : ℂ) * (a : ℂ)).im = 0 ∧ ((1 : ℂ) / (1/2 : ℝ)).im = 0
    simp
  · intro x _
    simp [reciprocal, liftReal, ← Complex.ofReal_div]
  · let P : MvPolynomial (Fin 1) ℂ := MvPolynomial.X 0
    have hs : (-P).support = P.support := by
      ext k
      simp [MvPolynomial.mem_support_iff]
    have hn : Polynomial.norm₁ (-P) = 1 := by
      rw [show Polynomial.norm₁ (-P) = Polynomial.norm₁ P by
        simp [Polynomial.norm₁, hs]]
      exact Polynomial.norm₁_X _
    refine ⟨1, reciprocalChain a ha, P, ?_, ?_⟩
    · intro z _
      simp [P, reciprocalChain]
    · simp only [Chain.weight, reciprocalChain, Fin.sum_univ_one]
      have hd : (-P).totalDegree = P.totalDegree := by
        simp only [MvPolynomial.totalDegree, hs]
      simp only [P] at hn hd ⊢
      rw [hn, hd]
      norm_num

end

end SharpLN.LN
