module

public import PeriodCyclic.Sphere

@[expose] public section

/-!
# The integral over each lifted simplex
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Differentiating the lifted barycentric coordinates
-/

section Velocity

open SharpLN.LN Boxes Cycles Volumes MvPolynomial

variable {k m n d : ℕ}

def inclusion (m : ℕ) : RealSpace m →L[ℝ] Vec m :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem real_poly_diff (p : RPoly m) (x : RealSpace m) : DifferentiableAt ℝ (fun z => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiableAt_const _
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul,eval_X]; exact hp.mul (differentiableAt_apply i x)

def baryLinear (n : ℕ) : RealSpace n →L[ℝ] RealSpace (n+1) := LinearMap.toContinuousLinearMap {
  toFun := fun x => Fin.cons (-(∑ i, x i)) x
  map_add' := fun x y => by
    funext i
    induction i using Fin.cases <;> simp [Finset.sum_add_distrib,add_comm]
  map_smul' := fun c x => by
    funext i
    induction i using Fin.cases <;> simp [Finset.mul_sum]
}

theorem bary_diff (x : RealSpace n) : HasFDerivAt bary (baryLinear n) x := by
  have he : bary (n := n) = fun x => (Fin.cons 1 0 : RealSpace (n+1)) + baryLinear n x := by
    funext z i
    change (Fin.cons (1-∑ j, z j) z : RealSpace (n+1)) i =
      (Fin.cons 1 0 : RealSpace (n+1)) i + (Fin.cons (-(∑ j, z j)) z : RealSpace (n+1)) i
    induction i using Fin.cases <;> simp [sub_eq_add_neg]
  rw [he]
  exact (baryLinear n).hasFDerivAt.const_add _

theorem sky_diff (s : Sphere.Orthant n) {x : RealSpace n} (hx : x ∈ interior (simplex n)) :
    DifferentiableAt ℝ (sky s) x := by
  apply differentiableAt_pi.mpr
  intro i
  have hh := (differentiableAt_apply i (bary x)).comp x (bary_diff x).differentiableAt
  exact (hh.sqrt (Converse.bary_positive hx i).ne').const_mul _

namespace Data

variable (S : Data k n d) (t : S.good) (s : Sphere.Orthant n)

theorem path_diff {x : RealSpace n} (hx : x ∈ interior (simplex n)) : DifferentiableAt ℝ (S.path t s) x := by
  let y := sky s x
  have hs : DifferentiableAt ℝ square y := differentiableAt_pi.mpr fun i => (differentiableAt_apply i y).pow 2
  have hb : DifferentiableAt ℝ (S.base t.val) y := (real_poly_diff (atSlot _ S.den) _).comp y hs
  have hr : DifferentiableAt ℝ (fun w => root (2*pole n d) (S.base t.val w)) y :=
    hb.rpow_const (.inl (S.base_pos _ t.property (sky_mem s (interior_subset hx))).ne')
  have hp : DifferentiableAt ℝ (S.place t.val) y :=
    (inclusion _).differentiableAt.comp y (hr.finCons differentiableAt_id)
  exact hp.comp x (sky_diff s hx)

theorem path_velocity {x : RealSpace n} (hx : x ∈ interior (simplex n)) (v : RealSpace n) (i : Fin (n+1)) :
    2*S.path t s x i.succ*fderiv ℝ (S.path t s) x v i.succ = ((baryLinear n v i : ℝ) : ℂ) := by
  have hd := S.path_diff t s hx
  have he : squares ∘ S.path t s =ᶠ[𝓝 x] inclusion (n+1) ∘ bary :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) fun _ hy => S.path_squares t s hy
  have ha := ((smooth_squares.differentiable (by simp) (S.path t s x)).hasFDerivAt.restrictScalars ℝ).comp
    x hd.hasFDerivAt
  have hb := (inclusion _).hasFDerivAt.comp x (bary_diff x)
  have hw := DFunLike.congr_fun (ha.fderiv.symm.trans (he.fderiv_eq.trans hb.fderiv)) v
  rw [← differential_squares]
  exact congrFun hw i

end Data

end Velocity

/-!
## The signed Jacobian of the sphere parametrization
-/

section Jac

open SharpLN.LN Boxes Cycles Volumes MvPolynomial

variable {k n d : ℕ}

def axes (x : RealSpace n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (Fin.cons (fun i => 2 * (bary x i : ℂ)) (fun j => embed (baryLinear n (Cycles.frame n j))))

theorem axes_sum (x : RealSpace n) (i : Fin (n+1)) : ∑ j, axes x i j = if i = 0 then 2 else 0 := by
  induction i using Fin.cases with
  | zero =>
    simp only [axes,Matrix.of_apply,Fin.cons_zero,↓reduceIte,← Finset.mul_sum,← Complex.ofReal_sum]
    simp [bary,Fin.sum_univ_succ]
  | succ i =>
    let v := Cycles.frame n i
    change (∑ j, (baryLinear n v j : ℂ)) = _
    have he : baryLinear n v = Fin.cons (-(∑ j, v j)) v := rfl
    simp [he,Fin.sum_univ_succ]

theorem axes_id (x : RealSpace n) (i j : Fin n) : axes x i.succ j.succ = if i = j then 1 else 0 := by
  change (Cycles.frame n i j : ℂ) = _
  by_cases h : i = j <;> simp [Cycles.frame,Pi.basisFun_apply,h,eq_comm]

theorem det_axes (x : RealSpace n) : (axes x).det = 2 := by
  let A := (axes x).updateCol 0 (fun i => if i = 0 then 2 else 0)
  have hh : A.det = (axes x).det := by
    simpa only [one_smul,axes_sum] using Matrix.det_updateCol_sum (axes x) 0 (fun _ => (1 : ℂ))
  have he : A.submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [A,axes_id,Matrix.one_apply]
  rw [← hh,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero,he,Matrix.det_one]
  simp [A]

namespace Data

variable (S : Data k n d) (t : S.good) (s : Sphere.Orthant n)

def speed (x : RealSpace n) : Vectors n := fun j => fderiv ℝ (S.path t s) x (Cycles.frame n j)

theorem jacobian {x : RealSpace n} (hx : x ∈ interior (simplex n)) :
    2^n * (∏ i : Fin (n+1), S.path t s x i.succ) * (minor (S.path t s x) (S.speed t s x)).det = 1 := by
  let u := S.path t s x
  let v := S.speed t s x
  let D := minor u v
  have hm : (Matrix.of fun a i : Fin (n+1) => (2*u i.succ) * D a i) = axes x := by
    ext a i
    induction a using Fin.cases with
    | zero =>
      change (2*u i.succ)*u i.succ = 2*(bary x i : ℂ)
      rw [mul_assoc,← pow_two]
      exact congrArg (fun z : ℂ => 2*z) (congrFun (S.path_squares t s (interior_subset hx)) i)
    | succ a => exact S.path_velocity t s hx (Cycles.frame n a) i
  have hd := Matrix.det_mul_row (fun i : Fin (n+1) => 2*u i.succ) D
  rw [hm,det_axes,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ] at hd
  change 2^n * (∏ i : Fin (n+1), u i.succ) * D.det = 1
  linear_combination -hd / 2

end Data

end Jac

/-!
## The integral over each lifted simplex
-/

section Integrate

open SharpLN.LN Boxes Cycles Volumes MvPolynomial MeasureTheory
open Cycles.Chains

variable {k n d : ℕ}

namespace Data

variable (S : Data k n d) (t : S.good) (s : Sphere.Orthant n)

theorem path_prod (x : RealSpace n) :
    (∏ i : Fin (n+1), S.path t s x i.succ) = (Sphere.orientation s * roots x : ℝ) := by
  simp only [path,place,head_succ,← Complex.ofReal_prod,sky,Sphere.orthant,Finset.prod_mul_distrib,
    Sphere.orientation,roots]

theorem path_weight {x : RealSpace n} (hx : x ∈ interior (simplex n)) :
    (S.fiber t.val).weight (S.path t s x) * (minor (S.path t s x) (S.speed t s x)).det =
      (Sphere.orientation s * roots x * plug t.val (bary x) S.num : ℝ) := by
  let u := S.path t s x
  let V := S.speed t s x
  let a := ∏ i : Fin (n+1), u i.succ
  have hp : ∏ i, squares u i = a^2 := by simp only [squares,a,Finset.prod_pow]
  have hb : eval (squares u) (S.fiber t.val).num = (plug t.val (bary x) S.num : ℂ) := by
    rw [show squares u = _ from S.path_squares t s (interior_subset hx)]
    exact complex_plug ..
  have hm : 2^n*a*(minor u V).det = 1 := S.jacobian t s hx
  change (S.fiber t.val).weight u * (minor u V).det = _
  rw [Fiber.weight,hp,hb]
  calc
    _ = (2^n*a*(minor u V).det) * a * (plug t.val (bary x) S.num : ℂ) := by ring
    _ = _ := by rw [hm,one_mul,show a = _ from S.path_prod t s x,← Complex.ofReal_mul]

theorem path_density {x : RealSpace n} (hx : x ∈ interior (simplex n)) :
    Cycles.density (project ∘ S.path t s) (S.fiber t.val).omega x = (Sphere.orientation s * S.density t.val x : ℝ) := by
  have hm := interior_subset hx
  have he : ∀ᶠ y in 𝓝 x, S.path t s y ∈ (S.fiber t.val).cone :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) fun _ hy => S.path_mem t s hy
  have hh := (S.fiber t.val).project_residue (S.clean t.property) (S.path_diff t s hx)
    (S.path_ne t s hm) he (Cycles.frame n)
  change Cycles.density (project ∘ S.path t s) (S.fiber t.val).omega x = (S.fiber t.val).residue (S.path t s x) (S.speed t s x) at hh
  rw [hh,Fiber.residue,S.path_height t s hm,S.path_weight t s hx,← Complex.ofReal_div,density]
  simp only [mul_div_assoc,mul_assoc]

theorem orthant_integral :
    integrate (((frame n).fiber S.bundle t.val).comp (S.orthant t s)) (S.fiber t.val).omega =
      (Sphere.orientation s * S.value t.val : ℝ) := by
  rw [integrate_eq (g := project ∘ S.path t s) _ (S.entered t s)]
  unfold simplexIntegral value
  rw [← integral_const_mul]
  refine Eq.trans (b := ∫ x in simplex n, (↑(Sphere.orientation s * S.density t.val x) : ℂ)) ?_ integral_ofReal
  apply integral_congr_ae
  rw [← Measure.restrict_congr_set (interior_simplex_ae n)]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  exact S.path_density t s hx

end Data

end Integrate

end
end SharpPeriods.Cyclic
