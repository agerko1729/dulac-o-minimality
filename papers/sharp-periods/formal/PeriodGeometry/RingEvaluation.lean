module

public import PeriodGeometry.DiscRing

@[expose] public section

/-!
# Evaluating local identities and logarithmic derivatives

A local ring identity gives equality throughout a neighborhood
in the affine chart. Weighted coordinate differentiation
agrees there with the corresponding logarithmic tangent field.
-/

noncomputable section

set_option autoImplicit false

open Set Filter MvPolynomial SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal
open SharpPeriods.Lattice SharpPeriods.HolomorphicGerm
open scoped Topology

namespace SharpPeriods.AlgebraicChart.Affine.Disc

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def includeLocal : D.Ring →+* Ambient n :=
  (holomorphic n).subtype.comp (affine D.germ_analytic).subtype

def raw : (Space (n+a) → ℂ) →+* Ambient n where
  toFun f := includeFun (f ∘ D.lift)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def Eval (t : D.Ring) (f : Space (n+a) → ℂ) : Prop := D.includeLocal t = D.raw f

theorem eval_poly (p : CPoly (n+a)) : D.Eval (D.pol p) (fun x => eval x p) := rfl

theorem eval_num (c : ℂ) : D.Eval (D.num c) (fun _ => c) :=
  congrArg Subtype.val (scalar_eq D.germ_analytic c)

def repr (t : D.Ring) := representative D.germ_analytic t

theorem repr_regular (t : D.Ring) : (D.repr t).regular D.center := by
  rw [← D.lift_zero]
  exact HolomorphicGerm.regular _ t

theorem eval_repr (t : D.Ring) : D.Eval t (D.repr t).value :=
  congrArg D.includeLocal (HolomorphicGerm.represents D.germ_analytic t).symm

theorem eval_marked (i : Fin n) : D.Eval (D.marked i) (fun x => A.u x i) := rfl

def euler (i : Fin n) : RingDerivative D.Ring :=
  let w := D.marked i * D.num (D.ρ : ℂ)⁻¹
  let H := D.params.diff (D.order i)
  { op :=
      { toFun := fun t => w * H.op t
        map_zero' := by rw [map_zero,mul_zero]
        map_add' x y := by rw [H.op.map_add,mul_add] }
    product b c := by
      change w * H.op (b*c) = w*H.op b*c + b*(w*H.op c)
      rw [H.product]; ring }

def calculus := RingDerivative.calculus D.euler

theorem regular_ring : D.calculus.Regular D.Ring := RingDerivative.regular _

def δ := D.calculus.base D.regular_ring

theorem derive (i : Fin n) (x : D.Ring) :
    D.δ i x = D.marked i * D.num (D.ρ : ℂ)⁻¹ * (D.params.diff (D.order i)).op x :=
  RingDerivative.base_eq D.euler _ _

namespace Eval

variable {D} {t v : D.Ring} {f g : Space (n+a) → ℂ}

theorem eq_near (ht : D.Eval t f) (hv : D.Eval v g) (he : t = v) :
    f =ᶠ[𝓝[A.part] D.center] g := by
  refine (D.lift_near _).mp ?_
  exact Germ.coe_eq.mp (ht.symm.trans ((congrArg D.includeLocal he).trans hv))

theorem eq_of_near (ht : D.Eval t f) (hv : D.Eval v g) (he : f =ᶠ[𝓝[A.part] D.center] g) : t = v := by
  apply Subtype.ext
  apply Subtype.ext
  exact ht.trans ((Germ.coe_eq.mpr ((D.lift_near (fun x => f x = g x)).mpr he)).trans hv.symm)

theorem zero : D.Eval 0 (fun _ => 0) := rfl

theorem one : D.Eval 1 (fun _ => 1) := rfl

theorem add (ht : D.Eval t f) (hv : D.Eval v g) : D.Eval (t+v) (fun x => f x + g x) :=
  congrArg₂ (·+·) ht hv

theorem sub (ht : D.Eval t f) (hv : D.Eval v g) : D.Eval (t-v) (fun x => f x - g x) :=
  congrArg₂ (·-·) ht hv

theorem mul (ht : D.Eval t f) (hv : D.Eval v g) : D.Eval (t*v) (fun x => f x * g x) :=
  congrArg₂ (·*·) ht hv

theorem pow (ht : D.Eval t f) (k : ℕ) : D.Eval (t^k) (fun x => (f x)^k) := by
  change D.includeLocal (t^k) = D.raw (f^k)
  rw [map_pow,map_pow,ht]

theorem sum {α : Type*} (s : Finset α) {u : α → D.Ring} {p : α → Space (n+a) → ℂ}
    (h : ∀ i ∈ s, D.Eval (u i) (p i)) : D.Eval (∑ i ∈ s, u i) (fun x => ∑ i ∈ s, p i x) := by
  rw [show (fun x => ∑ i ∈ s, p i x) = ∑ i ∈ s, p i from funext fun _ => (Finset.sum_apply ..).symm]
  rw [Eval,map_sum,map_sum]
  exact Finset.sum_congr rfl h

theorem product {α : Type*} (s : Finset α) {u : α → D.Ring} {p : α → Space (n+a) → ℂ}
    (h : ∀ i ∈ s, D.Eval (u i) (p i)) : D.Eval (∏ i ∈ s, u i) (fun x => ∏ i ∈ s, p i x) := by
  rw [show (fun x => ∏ i ∈ s, p i x) = ∏ i ∈ s, p i from funext fun _ => (Finset.prod_apply ..).symm]
  rw [Eval,map_prod,map_prod]
  exact Finset.prod_congr rfl h

theorem log (ht : D.Eval t f) (hf : AnalyticAt ℂ f D.center) (i : Fin n) :
    D.Eval (D.δ i t) (A.logDeriv i f) := by
  have hf' : AnalyticAt ℂ f (D.lift 0) := by rwa [D.lift_zero]
  have he : t.val = germ (hf'.comp D.germ_analytic) := Subtype.ext ht
  rw [derive]
  change ((D.marked i).val * (D.num _).val * partialValue (D.order i) t.val).val = _
  rw [he,partial_germ,num,scalar_eq]
  apply Germ.coe_eq.mpr
  filter_upwards [large_near,D.germ_analytic.continuousAt.eventually hf'.eventually_analyticAt] with z hz ha
  change A.u (D.lift z) i * (D.ρ : ℂ)⁻¹ * direction (D.order i) (fun w => f (D.lift w)) z =
    A.logDeriv i f (D.lift z)
  have hl : DifferentiableAt ℂ D.lift z := (D.selector.analytic _ hz).differentiableAt
  rw [direction_pull hl ha.differentiableAt,← differential,D.direction_lift hz,logDeriv,field,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,inv_mul_cancel_left₀ D.scale_ne]

end Eval

theorem δ_num (i : Fin n) (c : ℂ) : D.δ i (D.num c) = 0 := by
  refine ((D.eval_num c).log analyticAt_const i).eq_of_near Eval.zero ?_
  exact Eventually.of_forall fun _ => by simp [logDeriv]

theorem δ_marked (i j : Fin n) : D.δ i (D.marked j) = if i = j then D.marked j else 0 := by
  rw [derive]
  have hc (c) : (D.params.diff (D.order i)).op (D.num c) = 0 := by
    apply Subtype.ext
    change partialValue _ (D.num c).val = 0
    rw [num,scalar_eq,partial_constant]
  have he : (D.params.diff (D.order i)).op (D.marked j) =
      D.num (D.ρ : ℂ) * (if i = j then 1 else 0) := by
    rw [D.marked_rule,(D.params.diff _).op.map_add,(D.params.diff _).product,hc,hc,zero_mul,zero_add,zero_add]
    change _ * (D.params.diff (D.order i)).op (D.params.param (D.order j)) = _
    rw [D.params.transverse]
    simp only [D.order.injective.eq_iff]
  rw [he]
  by_cases hj : i = j
  · subst j
    simp only [↓reduceIte,mul_one,mul_assoc,← map_mul,inv_mul_cancel₀ D.scale_ne,map_one]
  · simp [hj]

end SharpPeriods.AlgebraicChart.Affine.Disc