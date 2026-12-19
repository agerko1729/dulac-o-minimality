module

public import PeriodGeometry.Torus

@[expose] public section

/-!
# The Cauchy formula on a polydisc

A bounded linear functional, independent of the chosen function
and evaluation point, represents interior values by the boundary
trace multiplied by the product of the one-dimensional kernels.
-/

noncomputable section

set_option autoImplicit false

open Metric Set Complex

namespace SharpPeriods.PolyCauchy

abbrev Point (n : ℕ) := Fin n → ℂ

variable {n : ℕ} (c : Point n) (R : ℝ)

def inside : Set (Point n) := {x | ∀ i, ‖x i-c i‖ < R}

def box : Set (Point n) := {x | ∀ i, ‖x i-c i‖ ≤ R}

theorem inside_open : IsOpen (inside c R) := by
  simp only [inside,ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt ((continuous_apply j).sub continuous_const).norm
    continuous_const

theorem box_eq (hR : 0 ≤ R) : box c R = closedBall c R := by
  ext x
  rw [mem_closedBall, dist_pi_le_iff hR]
  simp only [box,mem_ofPred_eq,dist_eq_norm]

def rim (u : Torus n) : Point n := fun j => c j + R * (u j : ℂ)

theorem rim_continuous : Continuous (rim c R) := by unfold rim; fun_prop

theorem rim_norm (hR : 0 ≤ R) (u : Torus n) (j : Fin n) : ‖rim c R u j - c j‖ = R := by
  simp [rim, abs_of_nonneg hR]

def mix (S : Finset (Fin n)) (x : Point n) (u : Torus n) : Point n :=
  fun j => if j ∈ S then rim c R u j else x j

theorem mix_mem (hR : 0 ≤ R) (S : Finset (Fin n)) (x : Point n) (hx : x ∈ inside c R) (u : Torus n) :
    mix c R S x u ∈ box c R := by
  intro i
  unfold mix
  split
  · exact (rim_norm c R hR _ _).le
  · exact (hx _).le

def kernel (i : Fin n) (x : Point n) (u : Torus n) :=
  (rim c R u i - c i) / (rim c R u i - x i)

def stage (f : Point n → ℂ) (S : Finset (Fin n)) (x : Point n) (u : Torus n) :=
  (∏ i ∈ S, kernel c R i x u) * f (mix c R S x u)

/-- Continuity and separate complex differentiability on a
neighborhood of the closed polydisc suffice. -/
def Separate (f : Point n → ℂ) : Prop :=
  ContinuousOn f (box c R) ∧ ∀ x ∈ box c R, ∀ i,
    DifferentiableAt ℂ (fun u => f (Function.update x i u)) (x i)

variable {c R}

private theorem circle (hR : 0 ≤ R) {f : Point n → ℂ} (hf : Separate c R f)
    {x : Point n} (hx : x ∈ box c R) (i : Fin n) (hi : ‖x i-c i‖ < R) (a : ℂ) :
    Real.circleAverage (fun z => ((z-c i)/(z-x i)) * (a*f (Function.update x i z))) (c i) R = a*f x := by
  have hm {z} (hz : z ∈ closedBall (c i) |R|) : Function.update x i z ∈ box c R := by
    intro j
    by_cases h : j = i
    · subst j
      simpa [abs_of_nonneg hR,dist_eq_norm] using hz
    · simpa [h] using hx j
  let g := fun z => a * f (Function.update x i z)
  have hg (z) (hz : z ∈ closedBall (c i) |R|) : DifferentiableAt ℂ g z := by
    have hh := hf.2 _ (hm hz) i
    simpa [g,Function.update_idem] using hh.const_mul a
  have hi' : x i ∈ ball (c i) |R| := by simpa [abs_of_nonneg hR,dist_eq_norm] using hi
  have h := circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable countable_empty
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    (fun z hz => hg z (ball_subset_closedBall hz.1)) hi'
  simpa only [smul_eq_mul,g,Function.update_eq_self] using h

private theorem step (hR : 0 ≤ R) {f : Point n → ℂ} (hf : Separate c R f) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ S) {x : Point n} (hx : x ∈ inside c R) {F : Functions n}
    (hF : ∀ u, F u = stage c R f (insert i S) x u) (u : Torus n) :
    average i F u = stage c R f S x u := by
  let y := mix c R S x u
  let a := ∏ j ∈ S, kernel c R j x u
  have hy : y i = x i := by simp [y,mix,hi]
  have hh (t : ℝ) : F (Function.update u i (Circle.exp t)) =
      ((circleMap (c i) R t - c i)/(circleMap (c i) R t - y i)) *
      (a*f (Function.update y i (circleMap (c i) R t))) := by
    let v := Function.update u i (Circle.exp t)
    have he : rim c R v i = circleMap (c i) R t := by simp [rim,v,circleMap]
    have hk {j} (hj : j ≠ i) : rim c R v j = rim c R u j := by simp [rim,v,hj]
    have hp : (∏ j ∈ S, kernel c R j x v) = a := by
      apply Finset.prod_congr rfl
      intro j hj
      simp only [kernel,hk (show j ≠ i by intro e; subst j; exact hi hj)]
    have hm : mix c R (insert i S) x v = Function.update y i (circleMap (c i) R t) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [mix,he]
      · simp [mix,y,hj,hk hj]
    change F v = _
    rw [hF,stage,Finset.prod_insert hi,hp,hm,kernel,he,hy,mul_assoc]
  rw [average_eval]
  simp_rw [hh]
  exact circle hR hf (x := y) (mix_mem c R hR S x hx u) i (by rw [hy]; exact hx i) a

/-- The integration operator is independent of the evaluation point. -/
theorem operator (S : Finset (Fin n)) :
    ∃ L : Functions n →L[ℂ] ℂ, ∀ (c : Point n) (R : ℝ), 0 ≤ R → ∀ f, Separate c R f →
      ∀ x ∈ inside c R, ∀ F : Functions n, (∀ u, F u = stage c R f S x u) → L F = f x := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨ContinuousMap.evalCLM ℂ 1,fun c R _ f _ x _ F hF => ?_⟩
    have he : mix c R ∅ x 1 = x := by funext j; simp [mix]
    simpa [stage,he] using hF 1
  | insert i S hi ih =>
    obtain ⟨L,hL⟩ := ih
    exact ⟨L.comp (average i),fun c R hR f hf x hx F hF =>
      hL c R hR f hf x hx (average i F) (step hR hf hi hx hF)⟩

end SharpPeriods.PolyCauchy