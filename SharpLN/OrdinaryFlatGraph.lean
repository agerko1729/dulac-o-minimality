module

public import SharpLN.OrdinaryCommutator
public import SharpLN.PathVariation

@[expose] public section

/-!
# All bracket jets vanish on a tangent graph

On a graph where two fields agree with constant parameter
directions, their bracket vanishes. Differentiating this identity
along either parameter direction gives all trajectory orders.
-/

namespace SharpLN.Ordinary

open MvPolynomial PathPolynomial Filter Function
open scoped Topology

noncomputable section

set_option autoImplicit false

variable {σ E : Type*} [Fintype σ] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem field_deriv (V : PolyField σ) (x : σ → ℝ) :
    HasFDerivAt (value V) (ContinuousLinearMap.pi fun j => gradient (V j) x) x :=
  hasFDerivAt_pi.mpr fun _ => polynomial_deriv _ _

theorem bracket_eval (V W : PolyField σ) (x : σ → ℝ) :
    value (bracket V W) x = VectorField.lieBracket ℝ (value V) (value W) x := by
  unfold VectorField.lieBracket
  rw [(field_deriv V x).fderiv, (field_deriv W x).fderiv]
  funext j
  change eval x (diff V (W j) - diff W (V j)) =
    gradient (W j) x (value V x) - gradient (V j) x (value W x)
  rw [map_sub, ← gradient_diff, ← gradient_diff]
  rfl

variable {U : Set E} {g : E → σ → ℝ} {V W : PolyField σ} {v w : E}

theorem flat_on_graph (hU : IsOpen U) (hg : ∀ y ∈ U, DifferentiableAt ℝ g y)
    (hv : ∀ y ∈ U, fderiv ℝ g y v = value V (g y))
    (p : MvPolynomial σ ℝ) (hp : ∀ y ∈ U, eval (g y) p = 0)
    {x : E} (hx : x ∈ U) : p ∈ flatIdeal V (g x) := by
  intro n
  induction n generalizing x with
  | zero => exact hp x hx
  | succ n ih =>
    let q := PathPolynomial.test V p n
    have he : (fun y => eval (g y) q) =ᶠ[𝓝 x] (fun _ => 0) :=
      eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih hy)
    have hd := (polynomial_deriv q (g x)).comp x (hg _ hx).hasFDerivAt
    have ht := DFunLike.congr_fun (hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)) v
    change gradient q (g x) (fderiv ℝ g x v) = 0 at ht
    rw [hv x hx] at ht
    change eval (g x) (diff V q) = 0
    rwa [← gradient_diff]

theorem brackets_flat (hU : IsOpen U) (hg : ∀ y ∈ U, ContDiffAt ℝ 2 g y)
    (hv : ∀ y ∈ U, fderiv ℝ g y v = value V (g y))
    (hw : ∀ y ∈ U, fderiv ℝ g y w = value W (g y))
    {x : E} (hx : x ∈ U) (j : σ) : bracket W V j ∈ flatIdeal V (g x) := by
  refine flat_on_graph hU (fun y hy => (hg y hy).differentiableAt (by norm_num)) hv _ ?_ hx
  intro y hy
  have h := PathVariation.bracket_on_graph g (value W) (value V) w v y (hg y hy)
    (field_deriv _ _).differentiableAt (field_deriv _ _).differentiableAt
    (eventually_of_mem (hU.mem_nhds hy) hw) (eventually_of_mem (hU.mem_nhds hy) hv)
  rw [← bracket_eval] at h
  exact congrFun h j

end
end SharpLN.Ordinary
