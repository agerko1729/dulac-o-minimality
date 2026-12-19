module

public import PeriodGeometry.PullRules
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-!
# Holomorphy of a nonsingular algebraic inverse chart

Select the unique solution of a square polynomial system in
an open neighborhood. The inverse function theorem gives
holomorphy without any separate continuity assumption.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Matrix SharpLN.LN SharpPeriods.Exponential MvPolynomial
open SharpPeriods.Boxes SharpPeriods.Horizontal
open scoped Topology ContDiff

namespace SharpPeriods.AlgebraicChart

variable {n m : ℕ}

def evaluate (P : Fin m → CPoly n) (x : Space n) : Space m := fun i => eval x (P i)

theorem eval_analytic (p : CPoly n) (x : Space n) : AnalyticAt ℂ (fun x => eval x p) x :=
  AnalyticOnNhd.eval_mvPolynomial p _ (mem_univ _)

theorem evaluate_analytic (P : Fin m → CPoly n) (x : Space n) : AnalyticAt ℂ (evaluate P) x :=
  AnalyticAt.pi fun i => eval_analytic (P i) x

theorem direction_eval (p : CPoly n) (x : Space n) (j : Fin n) :
    direction j (fun x => eval x p) x = eval x (pderiv j p) := by
  apply direction_eq_of_slice (eval_analytic p x).differentiableAt
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (x j) a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have he : HasDerivAt (fun z => (Function.update x j z) i) (eval x (pderiv j (X i))) (x j) := by
      by_cases h : i = j
      · subst i; simpa using hasDerivAt_id' (x j)
      · simpa [h,pderiv_X_of_ne h] using hasDerivAt_const (x j) (x i)
    simpa only [pderiv_mul,map_add,map_mul,eval_X,Function.update_eq_self] using hp.fun_mul he

def jacobian (P : Fin m → CPoly n) : Matrix (Fin m) (Fin n) (CPoly n) :=
  fun i j => pderiv j (P i)

def matrix (P : Fin m → CPoly n) (x : Space n) : Rect m n := (jacobian P).map (eval x)

theorem evaluate_derivative (P : Fin m → CPoly n) (x v : Space n) :
    fderiv ℂ (evaluate P) x v = matrix P x *ᵥ v := by
  funext i
  have hd := (ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp x
    (evaluate_analytic P x).differentiableAt.hasFDerivAt
  have hi : fderiv ℂ (fun x => eval x (P i)) x v = fderiv ℂ (evaluate P) x v i :=
    congrArg (fun L : Space n →L[ℂ] ℂ => L v) hd.fderiv
  rw [← hi,differential]
  simp only [mulVec,dotProduct,direction_eval,matrix,Matrix.map_apply,jacobian,mul_comm]

private theorem eval_equiv (P : Fin m → CPoly m) {x : Space m} (hx : IsUnit (matrix P x)) :
    ∃ L : Space m ≃L[ℂ] Space m, HasFDerivAt (evaluate P) (L : Space m →L[ℂ] Space m) x := by
  let f := fderiv ℂ (evaluate P) x
  have hi : Function.Injective f := by
    intro a b h
    apply Matrix.mulVec_injective_iff_isUnit.mpr hx
    rwa [← evaluate_derivative,← evaluate_derivative]
  let e := LinearEquiv.ofInjectiveEndo f.toLinearMap hi
  have he : (e.toContinuousLinearEquiv : Space m →L[ℂ] Space m) = f := by ext; rfl
  exact ⟨e.toContinuousLinearEquiv,by rw [he]; exact (evaluate_analytic P x).differentiableAt.hasFDerivAt⟩

/-- The open set may constrain both the independent coordinates
and the selected values. -/
structure Selector (n m : ℕ) (U : Set (Space n)) where
  isOpen : IsOpen U
  window : Set (Space n × Space m)
  open_window : IsOpen window
  equations : Fin m → CPoly m
  target : Fin m → CPoly n
  value : Space n → Space m
  within : ∀ x ∈ U, (x,value x) ∈ window
  equation : ∀ x ∈ U, evaluate equations (value x) = evaluate target x
  unique : ∀ x ∈ U, ∀ y, (x,y) ∈ window → evaluate equations y = evaluate target x → y = value x
  nonsingular : ∀ x ∈ U, IsUnit (matrix equations (value x))

variable {U : Set (Space n)} (P : Selector n m U)

theorem Selector.analytic : AnalyticOnNhd ℂ P.value U := by
  intro x hx
  obtain ⟨L,hL⟩ := eval_equiv P.equations (P.nonsingular x hx)
  let f := evaluate P.equations
  let g := evaluate P.target
  have he : f (P.value x) = g x := P.equation x hx
  have ha : ContDiffAt ℂ ω f (P.value x) := (evaluate_analytic _ _).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let t := ha.localInverse hL hn
  have ht : AnalyticAt ℂ t (g x) := he ▸ (ha.to_localInverse hL hn).analyticAt
  have ht' : t (g x) = P.value x := he ▸ ha.localInverse_apply_image hL hn
  have hr : ∀ᶠ y in 𝓝 (g x), f (t y) = y := by
    rw [← he]
    exact (ha.hasStrictFDerivAt' hL hn).eventually_right_inverse
  have hg := evaluate_analytic P.target x
  have hh : AnalyticAt ℂ (fun x => t (g x)) x := ht.comp hg
  have hw : (x,t (g x)) ∈ P.window := by rw [ht']; exact P.within x hx
  refine hh.congr ?_
  filter_upwards [P.isOpen.mem_nhds hx,hg.continuousAt.eventually hr,
    (continuousAt_id.prodMk hh.continuousAt) (P.open_window.mem_nhds hw)] with y hy hr hw
  exact P.unique y hy _ hw hr

theorem Selector.differential {x : Space n} (hx : x ∈ U) (j : Fin n) :
    matrix P.equations (P.value x) *ᵥ direction j P.value x =
      fun i => eval x (pderiv j (P.target i)) := by
  have he : (evaluate P.equations ∘ P.value) =ᶠ[𝓝 x] evaluate P.target :=
    (P.isOpen.eventually_mem hx).mono fun y hy => P.equation y hy
  have hd := (evaluate_analytic P.equations _).differentiableAt.hasFDerivAt.comp x
    (P.analytic x hx).differentiableAt.hasFDerivAt
  rw [← evaluate_derivative]
  change (fderiv ℂ (evaluate P.equations) (P.value x) ∘L fderiv ℂ P.value x) (Pi.single j 1) = _
  rw [← hd.fderiv,he.fderiv_eq,evaluate_derivative,mulVec_single_one]
  rfl

end SharpPeriods.AlgebraicChart