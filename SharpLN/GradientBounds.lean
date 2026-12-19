module

public import SharpLN.GradientPolynomial
public import SharpLN.RegularGradient
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Regular values of real gradients on product charts

The ordinary gradient is tested after multiplying each row
by its frame weight. These weights never vanish in the
counting domain. At a solution the derivative of each
weight is multiplied by zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular

noncomputable section

open Morse

variable {n m B d : ℕ} {A : Product (Fin n)} {l : ℝ}

private theorem partial_real {F : LN.Space n → ℂ} {f : R n → ℝ} {x : R n}
    (hd : DifferentiableAt ℂ F (complexify x))
    (he : F ∘ complexify =ᶠ[nhds x] Complex.ofRealCLM ∘ f) (i : Fin n) :
    partialD F (complexify x) i = (jet f x i : ℂ) := by
  have h := (hd.hasFDerivAt.restrictScalars ℝ).comp x complexify.hasFDerivAt
  have hr : f =ᶠ[nhds x] Complex.reCLM ∘ F ∘ complexify := by
    filter_upwards [he] with y hy
    exact (congrArg Complex.re hy).symm
  have hf := (Complex.reCLM.differentiableAt.comp x h.differentiableAt).congr_of_eventuallyEq hr
  have hd' := h.unique ((Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq he)
  have hs : complexify (Pi.single i 1) = Pi.single i 1 := by
    funext j; by_cases hj : j = i <;> simp [hj]
  rw [partialD_eq hd, ← hs]
  exact DFunLike.congr_fun hd' _

private theorem diff_of_injective {g : R n → R n} {x : R n}
    (hg : Function.Injective (fderiv ℝ g x)) : DifferentiableAt ℝ g x := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at hg
  have he : g = fun _ => g x := funext fun y => hg (by simp)
  rw [he] at hn
  exact hn (differentiableAt_const _)

def Product.realWeight (A : Product (Fin n)) (x : R n) (i : Fin n) :=
  if i ∈ A.euler then x i else 1

def Product.weightedJet (A : Product (Fin n)) (f : R n → ℝ) (a x : R n) (i : Fin n) :=
  A.realWeight x i * (jet f x i - a i)

theorem Product.weightedJet_regular (A : Product (Fin n)) {f : R n → ℝ} {a x : R n}
    (hx : complexify x ∈ A.K 1) (he : jet f x = a) (hi : Function.Injective (fderiv ℝ (jet f) x)) :
    DifferentiableAt ℝ (A.weightedJet f a) x ∧ A.weightedJet f a x = 0 ∧
      Function.Injective (fderiv ℝ (A.weightedJet f a) x) := by
  have hf := diff_of_injective hi
  have hn (i : Fin n) : A.realWeight x i ≠ 0 := by
    unfold realWeight
    split
    · simpa using (hx.2 i ‹_›).1
    · exact one_ne_zero
  have hw (i : Fin n) : DifferentiableAt ℝ (fun y => A.realWeight y i) x := by
    by_cases h : i ∈ A.euler
    · simp only [realWeight, ite_eq_left h]; exact differentiableAt_apply _ _
    · simp only [realWeight, ite_eq_right h]; exact differentiableAt_const _
  have hd (i : Fin n) : HasFDerivAt (fun y => A.weightedJet f a y i)
      (A.realWeight x i • fderiv ℝ (fun y => jet f y i) x) x := by
    have ht := (hw i).hasFDerivAt.fun_mul ((differentiableAt_pi.mp hf i).hasFDerivAt.sub_const (a i))
    simpa only [he, sub_self, zero_smul, add_zero, weightedJet] using ht
  have hdiff : DifferentiableAt ℝ (A.weightedJet f a) x :=
    differentiableAt_pi.mpr fun i => (hd i).differentiableAt
  have hrow (i : Fin n) (v : R n) :
      fderiv ℝ (A.weightedJet f a) x v i = A.realWeight x i * fderiv ℝ (jet f) x v i := by
    have ht := (hd i).fderiv
    rw [fderiv_apply hdiff, fderiv_apply hf] at ht
    exact DFunLike.congr_fun ht v
  refine ⟨hdiff, by ext; simp [weightedJet, he], ?_⟩
  intro v w hv
  apply hi
  funext i
  exact mul_left_cancel₀ (hn i) ((hrow i v).symm.trans ((congrFun hv i).trans (hrow i w)))

variable (G : Chain A l m B) (U : Set (R n)) (hU : IsOpen U)
  (hK : ∀ x ∈ U, complexify x ∈ A.K 1) (f : R n → ℝ)
  (H : Poly (Fin n) m) (hd : H.totalDegree ≤ d)
  (he : ∀ x ∈ U, onGraph H G.val (complexify x) = (f x : ℂ)) (a : R n)

include hU hK he in
theorem Chain.gradientTests_real {x : R n} (hx : x ∈ U) :
    G.system (G.gradientTests H hd a) (complexify x) = complexify (A.weightedJet f a x) := by
  have hp := A.K_subset_P G.enlarged (hK x hx)
  have he' : onGraph H G.val ∘ complexify =ᶠ[nhds x] Complex.ofRealCLM ∘ f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact he y hy
  funext i
  rw [G.gradientTests_eq _ _ _ hp, partial_real (G.onGraph_diff H hp) he']
  by_cases hi : i ∈ A.euler <;> simp [Product.frame, Product.weightedJet, Product.realWeight, hi]

include hU hK he in
theorem Chain.jet_regular {x : R n} (hx : x ∈ regular U (jet f) a) :
    G.IsRegularZero (G.gradientTests H hd a) (complexify x) := by
  obtain ⟨h, hval, hreg⟩ := hx
  have hreal : G.system (G.gradientTests H hd a) ∘ complexify =ᶠ[nhds x]
      complexify ∘ A.weightedJet f a := by
    filter_upwards [hU.mem_nhds h] with y hy
    exact G.gradientTests_real U hU hK f H hd he a hy
  obtain ⟨hf, hzero, hi⟩ := A.weightedJet_regular (hK x h) hval hreg
  exact G.real_regular _ (hK x h) hreal hf hzero hi

include G hU hK hd he in
/-- Each regular real preimage of the ordinary gradient lifts
to a regular complex zero of a single polynomial system. -/
theorem Chain.jet_bound (C : ℕ)
    (hP : ∀ N, RegularCounts n A.euler.card B (d + B) N → N ≤ C) :
    (regular U (jet f) a).encard ≤ C := by
  classical
  apply Set.encard_le_coe_iff_finite_ncard_le.mpr
  apply finite_of_bounded_samples
  intro S hS
  have hz (z) (h : z ∈ S.image complexify) : G.IsRegularZero (G.gradientTests H hd a) z := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact G.jet_regular U hU hK f H hd he a (hS hx)
  have hc : RegularCounts n A.euler.card B (d + B) S.card := by
    simpa only [Fintype.card_fin, Finset.card_image_of_injective S complexify_injective] using
      RegularCounts.mk G (G.gradientTests H hd a) (S.image complexify) hz
  exact_mod_cast hP _ hc

include hU hK he in
theorem Chain.real_output_diff {x : R n} (hx : x ∈ U) : DifferentiableAt ℝ f x := by
  have hr : f =ᶠ[nhds x] Complex.reCLM ∘ onGraph H G.val ∘ complexify := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (congrArg Complex.re (he y hy)).symm
  have h := ((G.onGraph_diff H (A.K_subset_P G.enlarged (hK x hx))).hasFDerivAt.restrictScalars ℝ).comp
    x complexify.hasFDerivAt
  exact (Complex.reCLM.differentiableAt.comp x h.differentiableAt).congr_of_eventuallyEq hr

include hU hK he in
theorem Chain.jet_diff {x : R n} (hx : x ∈ U) : DifferentiableAt ℝ (jet f) x := by
  let T := G.gradientTests H le_rfl 0
  have hp := G.system_diff T (A.K_subset_P G.enlarged (hK x hx))
  have h := (hp.hasFDerivAt.restrictScalars ℝ).comp x complexify.hasFDerivAt
  apply differentiableAt_pi.mpr
  intro i
  have hn (y : R n) (hy : y ∈ U) : A.realWeight y i ≠ 0 := by
    unfold Product.realWeight
    split
    · simpa using ((hK y hy).2 i ‹_›).1
    · exact one_ne_zero
  have hw : DifferentiableAt ℝ (fun y => A.realWeight y i) x := by
    by_cases hi : i ∈ A.euler
    · simp only [Product.realWeight, ite_eq_left hi]; exact differentiableAt_apply _ _
    · simp only [Product.realWeight, ite_eq_right hi]; exact differentiableAt_const _
  have ha : DifferentiableAt ℝ (fun y => (G.system T (complexify y) i).re) x :=
    Complex.reCLM.differentiableAt.comp x (differentiableAt_pi.mp h.differentiableAt i)
  apply (ha.fun_mul (hw.fun_inv (hn _ hx))).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  change jet f y i = (G.system T (complexify y) i).re / A.realWeight y i
  unfold T
  rw [eq_div_iff (hn _ hy), G.gradientTests_real U hU hK f H le_rfl he 0 hy]
  simp [Product.weightedJet, mul_comm]

end

end SharpLN.Annular
