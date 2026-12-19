module

public import PeriodCyclic.Projective

@[expose] public section

/-!
# Computing the ambient form on any homogeneous lift
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Cofactors as holomorphic coordinate wedges
-/

section Blade

open SharpLN.LN
open scoped Classical

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def swap (j i : Fin (n+1)) : Fin (n+2) := if i = j then 0 else i.succ

def block (j k : Fin (n+1)) : Point n →L[ℂ] Vec n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (swap j (k.succAbove i))

theorem replace_apply (u : Point n) (v : Vectors n) (j a i : Fin (n+1)) :
    replace u v j a i = stack u v a (swap j i) := by
  by_cases hi : i = j <;> simp [replace,minor,swap,hi]

theorem replace_det (u : Point n) (v : Vectors n) (j : Fin (n+1)) :
    (replace u v j).det =
      ∑ k : Fin (n+1), (-1)^k.val * u (swap j k) * (Matrix.of fun i a => block j k (v i) a).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : (replace u v j).submatrix Fin.succ k.succAbove = Matrix.of fun i a => block j k (v i) a := by
    ext i a
    simp [replace_apply,stack,block]
  rw [he,replace_apply,stack,Fin.cons_zero]

def cofactor (c : Point n → ℂ) (j k : Fin (n+1)) (u : Point n) :=
  c u * ((-1)^k.val * u (swap j k))

variable (D : E →L[ℝ] Point n) (c : Point n → ℂ) (j : Fin (n+1))

def blade (x : E) : E [⋀^Fin n]→L[ℝ] ℂ :=
  ∑ k, Sphere.form D (cofactor c j k) (block j k) x

theorem blade_apply (x : E) (v : Fin n → E) :
    blade D c j x v = c (D x) * (replace (D x) (D ∘ v) j).det := by
  simp only [blade,ContinuousAlternatingMap.sum_apply,Sphere.form_apply,replace_det,Finset.mul_sum,
    cofactor,Function.comp_apply,mul_assoc]

theorem smooth_blade {x : E} (h : ContDiffAt ℝ ⊤ c (D x)) : ContDiffAt ℝ ⊤ (blade D c j) x :=
  ContDiffAt.sum fun k _ =>
    ((h.mul (contDiffAt_const.mul (smooth_re_coord (swap j k)).contDiffAt)).comp x D.contDiff.contDiffAt).smul contDiffAt_const

theorem blade_exterior {x : E} (h : DifferentiableAt ℂ c (D x)) (v : Fin (n+1) → E)
    (hv : ¬ LinearIndependent ℂ (D ∘ v)) : extDeriv (blade D c j) x v = 0 := by
  have hc (k : Fin (n+1)) : DifferentiableAt ℂ (cofactor c j k) (D x) :=
    h.mul ((differentiableAt_const _).mul (differentiableAt_apply _ _))
  let B := fun k => Sphere.form D (cofactor c j k) (block j k)
  have hb (k : Fin (n+1)) : DifferentiableAt ℝ (B k) x :=
    (((hc k).restrictScalars ℝ).comp x D.differentiableAt).smul_const _
  suffices ∀ s : Finset (Fin (n+1)), extDeriv (fun y => ∑ k ∈ s, B k y) x v = 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hf : DifferentiableAt ℝ (fun y => ∑ k ∈ s, B k y) x := DifferentiableAt.fun_sum fun k _ => hb k
    rw [extDeriv_fun_add (hb i) hf,ContinuousAlternatingMap.add_apply,ih,add_zero]
    exact Sphere.exterior_zero D (hc i) _ v hv

end Blade

/-!
## A smooth ambient representative of the residue
-/

section Omega

open SharpLN.LN MvPolynomial
open scoped ComplexConjugate

variable {n d : ℕ}

namespace Fiber

variable (F : Fiber n d)

theorem smooth_edge (j : Fin (n+1)) : ContDiff ℂ ⊤ (fun u => F.edge u j) :=
  (contDiff_const.mul (smooth_coord j.succ)).mul ((smooth_poly _).comp smooth_squares)

theorem smooth_product (s : Finset (Fin (n+1))) :
    ContDiff ℂ ⊤ (fun u : Point n => ∏ i ∈ s, squares u i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((smooth_coord i.succ).pow 2).mul ih

theorem smooth_factor : ContDiff ℂ ⊤ F.factor :=
  (((contDiff_const.mul ((smooth_poly _).comp smooth_squares)).mul
    (smooth_product Finset.univ)).mul contDiff_const).mul ((smooth_coord 0).pow _)

def localCoeff (j : Fin (n+1)) (u : Point n) := F.factor u / F.edge u j

def localForm (j : Fin (n+1)) := blade (ContinuousLinearMap.id ℝ (Point n)) (F.localCoeff j) j

theorem local_apply (j : Fin (n+1)) (u : Point n) (v : Vectors n) :
    F.localForm j u v = F.patch j u v := by
  unfold localForm
  rw [blade_apply]
  exact div_mul_eq_mul_div ..

theorem smooth_coeff {u : Point n} {j : Fin (n+1)} (hj : F.edge u j ≠ 0) :
    ContDiffAt ℂ ⊤ (F.localCoeff j) u :=
  F.smooth_factor.contDiffAt.div (F.smooth_edge j).contDiffAt hj

def total (x : Ambient n) := ∑ i, ∑ j, F.edge (col i x) j * conj (F.edge (col i x) j)

def scaled (j : Fin (n+1)) (u : Point n) := F.factor u * conj (F.edge u j)

/-- Average over the homogeneous lifts supplied by all projector columns
and all residue patches with weights proportional to squared moduli. -/
def omega (x : Ambient n) : Cycles.Form n (ambient n) ℂ :=
  (F.total x)⁻¹ • ∑ i, ∑ j, blade (col i) (F.scaled j) j x

theorem total_ne_zero (hc : F.clean) {x : Ambient n} (hx : x ∈ F.locus) : F.total x ≠ 0 := by
  obtain ⟨i,hi⟩ := F.pivot hx
  have hn : col i x ≠ 0 := fun h => hi (congrFun h i)
  obtain ⟨j,hj⟩ := F.smooth hc (F.col_mem hx i) hn
  have hp : 0 < ∑ i, ∑ j, Complex.normSq (F.edge (col i x) j) := Finset.sum_pos'
    (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩⟩
  simp only [total,Complex.mul_conj,← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

theorem smooth_total : ContDiff ℝ ⊤ F.total := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have he := ((F.smooth_edge j).restrict_scalars ℝ).comp (col i).contDiff
  exact he.mul (Complex.conjCLE.contDiff.comp he)

theorem smooth_scaled (j : Fin (n+1)) : ContDiff ℝ ⊤ (F.scaled j) :=
  (F.smooth_factor.restrict_scalars ℝ).mul (Complex.conjCLE.contDiff.comp ((F.smooth_edge j).restrict_scalars ℝ))

theorem omega_smooth (hc : F.clean) {x : Ambient n} (hx : x ∈ F.locus) : ContDiffAt ℝ ⊤ F.omega x :=
  (F.smooth_total.contDiffAt.inv (F.total_ne_zero hc hx)).smul
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => smooth_blade (col i) _ j (F.smooth_scaled j).contDiffAt)

theorem omega_apply (x : Ambient n) (v : Fin n → Ambient n) :
    F.omega x v = (F.total x)⁻¹ * ∑ i, ∑ j, F.scaled j (col i x) * (replace (col i x) (col i ∘ v) j).det := by
  simp only [omega,ContinuousAlternatingMap.smul_apply,smul_eq_mul,ContinuousAlternatingMap.sum_apply,blade_apply]

theorem scaled_patch (j : Fin (n+1)) (u : Point n) (v : Vectors n) :
    F.scaled j u * (replace u v j).det = F.edge u j * conj (F.edge u j) * F.patch j u v := by
  by_cases he : F.edge u j = 0
  · simp [scaled,he]
  unfold scaled patch
  rw [mul_comm (F.edge u j),mul_assoc _ (F.edge u j),mul_div_cancel₀ _ he]
  ring

end Fiber

end Omega

/-!
## Computing the ambient form on any homogeneous lift
-/

section Pull

open SharpLN.LN
open scoped ComplexConjugate

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {h : E → Point n} {x : E}

theorem velocity (hd : DifferentiableAt ℝ h x) (hn : h x ≠ 0) (j : Fin (n+2)) (v : E) :
    col j (fderiv ℝ (project ∘ h) x v) = ratio (h x) j • fderiv ℝ h x v +
      fderiv ℝ (fun y => ratio (h y) j) x v • h x := by
  have hp := ((smooth_project hn).differentiableAt (by simp)).comp x hd
  let a := fun y => ratio (h y) j
  have ha : DifferentiableAt ℝ a x := ((smooth_ratio hn j).differentiableAt (by simp)).comp x hd
  have he : col j ∘ project ∘ h = a • h := funext (fun y => col_project j (h y))
  have hb := ((col j).hasFDerivAt.comp x hp.hasFDerivAt).fderiv
  rw [he] at hb
  have hv := hb.symm.trans (ha.hasFDerivAt.smul hd.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hv v

namespace Fiber

variable (F : Fiber n d)

theorem project_residue (hc : F.clean) (hd : DifferentiableAt ℝ h x) (hn : h x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, h y ∈ F.cone) (v : Fin n → E) :
    F.omega (project (h x)) (fun i => fderiv ℝ (project ∘ h) x (v i)) =
      F.residue (h x) (fun i => fderiv ℝ h x (v i)) := by
  let z := project (h x)
  let w := fun i => fderiv ℝ (project ∘ h) x (v i)
  let u := fun i => fderiv ℝ h x (v i)
  have hz : z ∈ F.locus := F.project_mem he.self_of_nhds hn
  have hp := ((smooth_project hn).differentiableAt (by simp)).comp x hd
  have ht (i : Fin (n+2)) (a : Fin n) : F.tangent (col i z) (col i (w a)) := by
    have hf := (col i).hasFDerivAt.comp x hp.hasFDerivAt
    have hm : ∀ᶠ y in 𝓝 x, (col i ∘ project ∘ h) y ∈ F.cone := by
      filter_upwards [he] with y hy
      simp only [Function.comp_apply,col_project]; exact F.cone_smul hy _
    have hd' := F.along hf.differentiableAt hm (v a)
    rw [hf.fderiv] at hd'
    exact hd'
  have hv (i : Fin (n+2)) (j : Fin (n+1)) :
      F.scaled j (col i z) * (replace (col i z) (col i ∘ w) j).det =
        F.edge (col i z) j * conj (F.edge (col i z) j) * F.residue (h x) u := by
    rw [F.scaled_patch]
    by_cases hj : F.edge (col i z) j = 0
    · simp [hj]
    have ha : ratio (h x) i ≠ 0 := by
      intro hi
      simp [z,col_project,hi,edge] at hj
    have hr : col i ∘ w = move (h x) u (ratio (h x) i) (fun a => fderiv ℝ (fun y => ratio (h y) i) x (v a)) :=
      funext fun a => velocity hd hn i (v a)
    rw [← F.regular (F.col_mem hz i) (show ∀ a, F.tangent (col i z) ((col i ∘ w) a) from ht i) hj,
      hr,show col i z = _ from col_project i (h x),F.residue_move _ _ _ ha]
  change F.omega z w = F.residue (h x) u
  simp only [omega_apply,hv,← Finset.sum_mul]
  exact inv_mul_cancel_left₀ (F.total_ne_zero hc hz) _

end Fiber

end Pull

end
end SharpPeriods.Cyclic
