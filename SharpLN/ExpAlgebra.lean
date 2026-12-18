module

public import SharpLN.MarginOutputs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Real expressions with finitely many exponential outputs

Only the real exponents and the base outputs are required
to be real. The underlying chain can be complex. Costs
refer to degrees, independent of coefficients and of the
size of the real exponential values.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Annular.Rectangle

noncomputable section

open Set Morse

variable {B r d e : ℕ} {T : Rectangle B} {g : Fin r → T.states → ℝ} {f h : T.states → ℝ}

inductive Algebra (T : Rectangle B) (g : Fin r → T.states → ℝ) : ℕ → (T.states → ℝ) → Prop where
  | base {d : ℕ} {f : T.states → ℝ} : T.test d f → Algebra T g d f
  | exp (i : Fin r) : Algebra T g 1 (fun x => Real.exp (g i x))
  | mono {d e : ℕ} {f : T.states → ℝ} : Algebra T g d f → d ≤ e → Algebra T g e f
  | congr {d : ℕ} {f h : T.states → ℝ} : Algebra T g d f → EqOn f h T.box → Algebra T g d h
  | add {d : ℕ} {f h : T.states → ℝ} : Algebra T g d f → Algebra T g d h → Algebra T g d (fun x => f x + h x)
  | mul {d e : ℕ} {f h : T.states → ℝ} : Algebra T g d f → Algebra T g e h → Algebra T g (d+e) (fun x => f x * h x)

def weighted (T : Rectangle B) (i : Fin T.dim) (f : T.states → ℝ) (x : T.states) :=
  T.A.realWeight x i * jet f x i

theorem weight_ne {x : T.states} (hx : x ∈ T.box) (i : Fin T.dim) : T.A.realWeight x i ≠ 0 := by
  unfold Product.realWeight
  split
  · simpa using ((T.within x hx).2 i ‹_›).1
  · exact one_ne_zero

theorem weight_test (i : Fin T.dim) : T.test 1 (fun x => T.A.realWeight x i) := by
  by_cases he : i ∈ T.A.euler
  · simp only [Product.realWeight, ite_eq_left he]; exact Output.coordinate _
  · simp only [Product.realWeight, ite_eq_right he]; exact test_const 1

theorem test_diff (hf : T.test d f) {x : T.states} (hx : x ∈ T.box) : DifferentiableAt ℝ f x := by
  obtain ⟨P, _, he⟩ := hf
  exact T.chain.real_output_diff T.box (box_open _ _) T.within f P he hx

theorem test_weighted (hf : T.test d f) (i : Fin T.dim) : T.test (d+B) (T.weighted i f) := by
  obtain ⟨P, hd, he⟩ := hf
  let Q := T.chain.gradientTests P hd 0
  refine ⟨Q.test i, Q.degree_le _, fun x hx => ?_⟩
  have ht := congrFun (T.chain.gradientTests_real T.box (box_open _ _) T.within f P hd he 0 hx) i
  change onGraph (Q.test i) _ _ = ((T.A.realWeight x i * (jet f x i - 0) : ℝ) : ℂ) at ht
  simpa only [weighted, sub_zero] using ht

namespace Algebra

theorem const (c : ℝ) : T.Algebra g d (fun _ => c) := .base (test_const c)

theorem sub (hf : T.Algebra g d f) (hh : T.Algebra g d h) : T.Algebra g d (fun x => f x - h x) := by
  have ha := (const (d := 0) (-1)).mul hh
  simp only [zero_add, neg_one_mul] at ha
  exact (hf.add ha).congr (fun _ _ => (sub_eq_add_neg _ _).symm)

theorem zero_rows {g : Fin 0 → T.states → ℝ} (hf : T.Algebra g d f) : T.test d f := by
  induction hf with
  | base h => exact h
  | exp i => exact i.elim0
  | mono _ h ih => exact Output.mono ih h
  | congr _ h ih =>
    obtain ⟨P, hd, he⟩ := ih
    exact ⟨P, hd, fun x hx => (he x hx).trans (congrArg Complex.ofReal (h hx))⟩
  | add _ _ ih ih' => exact test_add ih ih'
  | mul _ _ ih ih' => exact Output.mul ih ih'

variable (hg : ∀ i, T.test B (g i))

include hg in
theorem diff (hf : T.Algebra g d f) {x : T.states} (hx : x ∈ T.box) : DifferentiableAt ℝ f x := by
  induction hf with
  | base h => exact test_diff h hx
  | exp i => exact (test_diff (hg i) hx).exp
  | mono _ _ ih => exact ih
  | congr _ h ih => exact ih.congr_of_eventuallyEq (h.symm.eventuallyEq_of_mem ((box_open _ _).mem_nhds hx))
  | add _ _ ih ih' => exact ih.fun_add ih'
  | mul _ _ ih ih' => exact ih.fun_mul ih'

include hg in
theorem derivative (hf : T.Algebra g d f) (i : Fin T.dim) :
    T.Algebra g (d + 2*B) (T.weighted i f) := by
  induction hf with
  | base h => exact (base (test_weighted h i)).mono (by omega)
  | exp j =>
    have h := (exp (T := T) (g := g) j).mul (base (test_weighted (hg j) i))
    refine (h.mono (by omega)).congr (fun x hx => ?_)
    have ht := (test_diff (hg j) hx).hasFDerivAt.exp.fderiv
    simp only [weighted, jet, ht, smul_apply, smul_eq_mul]
    ring
  | mono _ h ih => exact ih.mono (by omega)
  | congr _ h ih =>
    refine ih.congr (fun x hx => ?_)
    have ht := (h.eventuallyEq_of_mem ((box_open _ _).mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    simp only [weighted, jet, ht]
  | add hf hh ih ih' =>
    refine (ih.add ih').congr (fun x hx => ?_)
    have ht := ((hf.diff hg hx).hasFDerivAt.fun_add (hh.diff hg hx).hasFDerivAt).fderiv
    simp only [weighted, jet, ht, add_apply, mul_add]
  | @mul d e f h hf hh ih ih' =>
    have h₁ := (hf.mul ih').mono (show d + (e + 2*B) ≤ d+e+2*B by omega)
    have h₂ := (hh.mul ih).mono (show e + (d + 2*B) ≤ d+e+2*B by omega)
    refine (h₁.add h₂).congr (fun x hx => ?_)
    have ht := ((hf.diff hg hx).hasFDerivAt.fun_mul (hh.diff hg hx).hasFDerivAt).fderiv
    simp only [weighted, jet, ht, add_apply, smul_apply, smul_eq_mul]
    ring

include hg in
theorem jet_diff (hf : T.Algebra g d f) {x : T.states} (hx : x ∈ T.box) :
    DifferentiableAt ℝ (jet f) x := by
  apply differentiableAt_pi.mpr
  intro i
  have hd := (hf.derivative hg i).diff hg hx
  have hw := test_diff (weight_test (T := T) i) hx
  apply (hd.fun_mul (hw.fun_inv (weight_ne hx i))).congr_of_eventuallyEq
  filter_upwards [(box_open _ _).mem_nhds hx] with y hy
  change jet f y i = T.weighted i f y / T.A.realWeight y i
  rw [weighted, mul_div_cancel_left₀ _ (weight_ne hy i)]

end Algebra

end

end SharpLN.Annular.Rectangle
