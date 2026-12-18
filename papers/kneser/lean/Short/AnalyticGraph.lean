import Short.AnalyticPresentation
import AbelFormalization.FiniteImplicitRegularZeroGraphLift
import AbelFormalization.RegularZeroEquationScaling

/-! Tangents to the graph of the chosen unbounded and bounded arguments. -/

noncomputable section
open AbelFormalization Set Function
namespace Short.AnalyticLift
set_option autoImplicit false

variable {m n : ℕ} (a : Fin m → Aff n)

def hs (i : Fin m) (z : Space m n) : ℝ := z.1.1 i - (1 + (a i z.2)^2)
def hw (i : Fin m) (z : Space m n) : ℝ := (1 + (a i z.2)^2) * z.1.2 i - a i z.2

theorem hs_mem (A : ℝ → ℝ) (i : Fin m) : hs a i ∈ base A m n := by
  exact (base A m n).sub_mem
    (restrictedSCoordinate_mem_base (unitBox m) (generators A m n) i)
    ((base A m n).add_mem (base A m n).one_mem ((base A m n).pow_mem (affine_mem (a i)) 2))

theorem hw_mem (A : ℝ → ℝ) (i : Fin m) : hw a i ∈ base A m n := by
  let B := base A m n
  exact B.sub_mem (B.mul_mem (B.add_mem B.one_mem (B.pow_mem (affine_mem (a i)) 2))
    (restrictedWCoordinate_mem_base (unitBox m) (generators A m n) i)) (affine_mem (a i))

abbrev ProductSpace (m n : ℕ) := RealEuclidean n × Added m

def swap : ProductSpace m n ≃L[ℝ] Space m n :=
  ContinuousLinearEquiv.prodComm ℝ (RealEuclidean n) (Added m)

def graphRow (q : ProductSpace m n) : Added m :=
  (fun i ↦ hs a i (swap q), fun i ↦ hw a i (swap q))

theorem graphRow_zero (x : RealEuclidean n) : graphRow a (x, added a x) = 0 := by
  apply Prod.ext
  · funext i
    change 1 + (a i x)^2 - (1 + (a i x)^2) = 0
    exact sub_self _
  · funext i
    change (1 + (a i x)^2) * (a i x / (1 + (a i x)^2)) - a i x = 0
    rw [mul_div_cancel₀ _ (by positivity), sub_self]

theorem productDiff {A : ℝ → ℝ} (hA : AnalyticOnNhd ℝ A (Ioi 0))
    {w : ℕ} {P : Fin w → Space m n → ℝ} (hP : ∀ i, P i ∈ base A m n)
    (x : RealEuclidean n) :
    DifferentiableAt ℝ (fun q : ProductSpace m n ↦ fun i ↦ P i (swap q)) (x, added a x) := by
  apply differentiableAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℝ (P i) (swap (x, added a x)) :=
    (base_analytic hA a (hP i) x).differentiableAt
  exact hd.comp (x, added a x) swap.differentiableAt

/-- Vertical Jacobian, an invertible diagonal map. -/
def vertical (x : RealEuclidean n) : Added m →L[ℝ] Added m :=
  (ContinuousLinearMap.fst ℝ (RealEuclidean m) (RealEuclidean m)).prod
    ((coordinatewiseMulCLM (fun i ↦ 1 + (a i x)^2)).comp
      (ContinuousLinearMap.snd ℝ (RealEuclidean m) (RealEuclidean m)))

theorem graphVertical (x : RealEuclidean n)
    (hd : DifferentiableAt ℝ (graphRow a) (x, added a x)) :
    Function.Surjective (finiteGraphLiftZBlock (fderiv ℝ (graphRow a) (x, added a x))) := by
  let t : Added m → ProductSpace m n := fun y ↦ (x, y)
  let y := added a x
  let D : Added m →L[ℝ] ProductSpace m n :=
    (0 : Added m →L[ℝ] RealEuclidean n).prod (ContinuousLinearMap.id ℝ (Added m))
  have ht : HasFDerivAt t D y := (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hc : HasFDerivAt (graphRow a ∘ t) ((fderiv ℝ (graphRow a) (x, y)).comp D) y :=
    hd.hasFDerivAt.comp y ht
  let b : Added m := (fun i ↦ 1 + (a i x)^2, fun i ↦ a i x)
  have heq : graphRow a ∘ t = fun z ↦ vertical a x z - b := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      change (1 + (a i x)^2) * z.2 i - a i x =
        coordinatewiseMulCLM (fun i ↦ 1 + (a i x)^2) z.2 i - a i x
      rw [coordinatewiseMulCLM_apply]
  rw [heq] at hc
  have hmap := hc.unique ((vertical a x).hasFDerivAt.sub_const b)
  intro z
  let u : Added m := (z.1, fun i ↦ z.2 i / (1 + (a i x)^2))
  refine ⟨u, ?_⟩
  change ((fderiv ℝ (graphRow a) (x, y)).comp D) u = z
  rw [hmap]
  apply Prod.ext
  · rfl
  · funext i
    change coordinatewiseMulCLM (fun i ↦ 1 + (a i x)^2) u.2 i = z.2 i
    rw [coordinatewiseMulCLM_apply]
    exact mul_div_cancel₀ _ (by positivity)

def lifted (P : Fin n → Space m n → ℝ) (q : ProductSpace m n) : RealEuclidean n :=
  fun i ↦ P i (swap q)

theorem graph_regular {A : ℝ → ℝ} (hA : AnalyticOnNhd ℝ A (Ioi 0))
    {F : RealEuclidean n → RealEuclidean n}
    {P Q : Fin n → Space m n → ℝ}
    (hP : ∀ i, P i ∈ base A m n) (hQ : ∀ i, Q i ∈ base A m n)
    (hQ0 : ∀ i x, Q i (source a x) ≠ 0)
    (he : ∀ i x, Q i (source a x) * F x i = P i (source a x))
    {x : RealEuclidean n} (hfx : DifferentiableAt ℝ F x)
    (hx : x ∈ regularZeroSet Set.univ F) :
    (x, added a x) ∈ regularZeroSet Set.univ
      (finiteImplicitGraphLiftSystem (lifted P) (graphRow a)) := by
  let d : RealEuclidean n → RealEuclidean n := fun y i ↦ Q i (source a y)
  have hd : DifferentiableAt ℝ d x := differentiableAt_pi.mpr fun i ↦
    ((base_analytic hA a (hQ i) x).comp (f := source a) (source_analytic a x)).differentiableAt
  have hf : DifferentiableAt ℝ (lifted P) (x, added a x) := productDiff a hA hP x
  have hh : DifferentiableAt ℝ (graphRow a) (x, added a x) :=
    (productDiff a hA (hs_mem a A) x).prodMk (productDiff a hA (hw_mem a A) x)
  have hx' := (mem_regularZeroSet_coordinatewise_mul_iff hfx hd (fun i ↦ hQ0 i x)).mpr hx
  have he' : (fun y i ↦ d y i * F y i) = finiteGraphSubstitution (lifted P) (added a) := by
    funext y i
    exact he i y
  rw [he'] at hx'
  exact (mem_regularZeroSet_finiteImplicitGraphLift_iff hf hh
    (added_analytic a x).differentiableAt (Filter.Eventually.of_forall (graphRow_zero a))
    (graphVertical a x hh)).mp hx'

end Short.AnalyticLift
