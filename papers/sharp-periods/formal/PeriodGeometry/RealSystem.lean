module

public import PeriodGeometry.PullRules
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Horizontal real branches admit complex horizontal germs

The real parameter map can be an inclusion of real points, a
complex Cartesian parametrization or a differentiable base change.
We assume first derivatives on an open real parameter domain.
-/

noncomputable section

set_option autoImplicit false

open Set Filter Metric Matrix SharpLN.LN SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realVector (X : E → Vector r) (x v : E) (a : Fin r) : ℂ :=
  fderiv ℝ (fun y => X y a) x v

def realMatrix (A : E → Mat r) (x v : E) : Mat r :=
  fun a b => fderiv ℝ (fun y => A y a b) x v

private theorem real_action {A : E → Mat r} {X : E → Vector r} {x : E}
    (ha : ∀ a b, DifferentiableAt ℝ (fun y => A y a b) x)
    (hx : ∀ a, DifferentiableAt ℝ (fun y => X y a) x) (v : E) :
    realVector (fun y => A y *ᵥ X y) x v = realMatrix A x v *ᵥ X x + A x *ᵥ realVector X x v := by
  funext a
  simp only [realVector,realMatrix,mulVec,dotProduct,Pi.add_apply,← Finset.sum_add_distrib]
  have hf (i) : DifferentiableAt ℝ (fun y => A y a i * X y i) x := (ha a i).mul (hx i)
  rw [fderiv_fun_sum (u := Finset.univ) (fun i _ => hf i),_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (ha a i) (hx i),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

namespace Ordinary

variable (B : Ordinary n r) {U : Set (Space n)} {W : Set E} {φ : E → Space n} {X : E → Vector r}

/-- A section differentiable on an open set of real parameters
with the ordinary pulled-back connection equation. -/
structure RealSolution (W : Set E) (φ : E → Space n) (X : E → Vector r) : Prop where
  isOpen : IsOpen W
  maps : MapsTo φ W B.base
  diff : ∀ x ∈ W, DifferentiableAt ℝ φ x
  section_diff : ∀ x ∈ W, ∀ i, DifferentiableAt ℝ (fun y => X y i) x
  eqn : ∀ x ∈ W, ∀ v,
    realVector X x v = combine (fun i => B.left i (φ x)) (fderiv ℝ φ x v) *ᵥ X x

variable {B} (F : B.Frame U) (Y : B.RealSolution W φ X)

theorem Frame.real_back {x : E} (hφ : DifferentiableAt ℝ φ x) (hx : φ x ∈ U) (v : E) :
    realMatrix (fun x => F.back (φ x)) x v =
      -(F.back (φ x) * combine (fun i => B.left i (φ x)) (fderiv ℝ φ x v)) := by
  rw [mul_combine]
  ext a b
  have he (i) := congrArg (fun M : Mat r => M a b) (F.rule_back (φ x) hx i)
  change ∀ i, direction i (fun y => F.back y a b) (φ x) = -(F.back (φ x)*B.left i (φ x)) a b at he
  simp only [realMatrix,Matrix.neg_apply,combine_apply,
    real_pull hφ (F.analytic_back a b _ hx).differentiableAt,he,mul_neg,Finset.sum_neg_distrib]

include Y in
theorem Frame.real_constant {x : E} (hx : x ∈ W) (ho : IsOpen U) (hu : φ x ∈ U) :
    ∀ᶠ y in 𝓝 x, F.back (φ y) *ᵥ X y = F.back (φ x) *ᵥ X x := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Y.isOpen.mem_nhds hx) ((Y.diff x hx).continuousAt (ho.mem_nhds hu)))
  let M := fun x => F.back (φ x)
  let V := fun y => M y *ᵥ X y
  have hm (y) (hy : y ∈ ball x δ) (a b) : DifferentiableAt ℝ (fun z => M z a b) y := by
    have ha : DifferentiableAt ℝ (fun z => F.back z a b) (φ y) :=
      ((F.analytic_back a b _ (hs hy).2).differentiableAt.hasFDerivAt.restrictScalars ℝ).differentiableAt
    exact ha.comp y (Y.diff y (hs hy).1)
  have hd (a) (y) (hy : y ∈ ball x δ) : DifferentiableAt ℝ (fun y => V y a) y := by
    simp only [V,mulVec,dotProduct]
    exact DifferentiableAt.fun_sum fun i _ => (hm y hy a i).mul (Y.section_diff y (hs hy).1 i)
  have he (y) (hy : y ∈ ball x δ) (v : E) : realVector V y v = 0 := by
    unfold V
    rw [real_action (hm y hy) (Y.section_diff y (hs hy).1), Y.eqn y (hs hy).1 v]
    unfold M
    rw [F.real_back (Y.diff y (hs hy).1) (hs hy).2,neg_mulVec,mulVec_mulVec,neg_add_cancel]
  filter_upwards [ball_mem_nhds x hδ] with y hy
  funext a
  apply isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun z hz => (hd a z hz).differentiableWithinAt) _ hy (mem_ball_self hδ)
  intro z hz
  exact ContinuousLinearMap.ext fun v => congrFun (he z hz v) a

include Y in
theorem RealSolution.germ {x : E} (hx : x ∈ W) :
    ∃ U, IsOpen U ∧ U ⊆ B.base ∧ φ x ∈ U ∧
      ∃ Z, Section U B.left Z ∧ ∀ᶠ y in 𝓝 x, X y = Z (φ y) := by
  obtain ⟨U,ho,hU,hu,⟨F⟩⟩ := B.frame (Y.maps hx)
  let v := F.back (φ x) *ᵥ X x
  refine ⟨U,ho,hU,hu,_,F.apply v,?_⟩
  filter_upwards [F.real_constant Y hx ho hu,(Y.diff x hx).continuousAt (ho.mem_nhds hu)] with y hy hy'
  unfold v
  rw [← hy, mulVec_mulVec,mul_eq_one_symm (F.inv _ hy'),one_mulVec]

end Ordinary

end SharpPeriods.Horizontal