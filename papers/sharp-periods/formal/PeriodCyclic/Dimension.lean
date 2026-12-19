module

public import PeriodCyclic.Residue
public import PeriodSphere.Exterior

@[expose] public section

/-!
# The affine charts have complex tangent dimension exactly n
-/

namespace SharpPeriods.Cyclic

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The differential of the defining polynomial
-/

section PolyD

open MvPolynomial
open scoped Classical

variable {m n d : ℕ}

theorem smooth_coord (i : Fin m) : ContDiff ℂ ⊤ (fun x : Vec m => x i) :=
  contDiff_apply ℂ (fun _ : Fin m => ℂ) i

theorem smooth_poly (p : P m ℂ) : ContDiff ℂ ⊤ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul,eval_X]; exact hp.mul (smooth_coord i)

theorem differential (p : P m ℂ) (x v : Vec m) :
    fderiv ℂ (fun y => eval y p) x v = ∑ i, eval x (pderiv i p)*v i := by
  have hd (p : P m ℂ) := (smooth_poly p).differentiable (by simp) x
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,fderiv_fun_add (hd p) (hd q),add_apply,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj := hasFDerivAt_apply (𝕜 := ℂ) j x
    simp only [pderiv_mul,eval_mul,eval_add,eval_X,pderiv_X,fderiv_fun_mul (hd p) hj.differentiableAt,
      hj.fderiv,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,hp,add_mul,Finset.sum_add_distrib]
    rw [add_comm,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · simp [Pi.single_apply,apply_ite,ite_mul]

theorem smooth_squares : ContDiff ℂ ⊤ (squares (n := n)) :=
  contDiff_pi.mpr fun i => (smooth_coord i.succ).pow 2

theorem differential_power (x v : Vec m) (i : Fin m) (r : ℕ) :
    fderiv ℂ (fun y : Vec m => y i ^ r) x v = r * x i ^ (r-1) * v i := by
  have hd := (hasFDerivAt_apply (𝕜 := ℂ) i x).pow r
  rw [hd.fderiv,smul_apply,smul_eq_mul,nsmul_eq_mul]
  rfl

theorem differential_squares (u v : Point n) (i : Fin (n+1)) :
    fderiv ℂ squares u v i = 2*u i.succ*v i.succ := by
  have hi := DFunLike.congr_fun (fderiv_apply (smooth_squares.differentiable (by simp) u) i) v
  change fderiv ℂ (fun u : Point n => u i.succ^2) u v = fderiv ℂ squares u v i at hi
  rw [← hi,differential_power]
  norm_num

namespace Fiber

variable (F : Fiber n d)

theorem smooth_eqn : ContDiff ℂ ⊤ F.eqn :=
  ((smooth_poly F.den).comp smooth_squares).sub ((smooth_coord 0).pow _)

theorem gradient (u v : Point n) :
    fderiv ℂ F.eqn u v = (∑ i, F.edge u i * v i.succ) - axis (d := d) u * v 0 := by
  let a := (fun y => eval y F.den) ∘ squares
  let b := fun u : Point n => u 0 ^ (2*pole n d)
  have hp := (smooth_poly F.den).differentiable (by simp) (squares u)
  have hs := smooth_squares.differentiable (by simp) u
  have hb : DifferentiableAt ℂ b u := ((hasFDerivAt_apply (𝕜 := ℂ) 0 u).pow _).differentiableAt
  change fderiv ℂ (a-b) u v = _
  rw [fderiv_sub (hp.comp u hs) hb,sub_apply,show fderiv ℂ b u v = _ from differential_power u v 0 _,
    fderiv_comp u hp hs,ContinuousLinearMap.comp_apply,differential]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [differential_squares,edge]; ring

theorem tangent_iff (u v : Point n) : F.tangent u v ↔ fderiv ℂ F.eqn u v = 0 := by
  rw [F.gradient,sub_eq_zero]; rfl

theorem gradient_basis (u : Point n) (i : Fin (n+1)) :
    fderiv ℂ F.eqn u (Pi.single i.succ 1) = F.edge u i := by
  rw [F.gradient]
  simp [Pi.single_apply,mul_ite,Ne.symm (Fin.succ_ne_zero i)]

end Fiber

end PolyD

/-!
## The affine charts have complex tangent dimension exactly n
-/

section Dim

open MvPolynomial

variable {n d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Fiber

variable (F : Fiber n d)

def constraints (u : Point n) (j : Fin (n+2)) : Point n →ₗ[ℂ] Vec 2 :=
  LinearMap.pi ![LinearMap.proj j, (fderiv ℂ F.eqn u).toLinearMap]

theorem submersion (hc : F.clean) {u : Point n} (hu : u ∈ F.cone) {j : Fin (n+2)} (hj : u j = 1) :
    Function.Surjective (F.constraints u j) := by
  have hn : u ≠ 0 := by intro h; simp [h] at hj
  obtain ⟨i,hi⟩ := F.smooth hc hu hn
  have hr := (F.tangent_iff u u).mp (F.radial hu)
  intro a
  let b : Point n := (a 1 / F.edge u i) • Pi.single i.succ 1
  refine ⟨b + (a 0 - b j) • u,?_⟩
  ext k
  fin_cases k
  · change b j + (a 0 - b j)*u j = a 0
    rw [hj,mul_one]; ring
  · change fderiv ℂ F.eqn u (b + (a 0 - b j) • u) = a 1
    simp only [map_add,map_smul,hr,mul_zero,add_zero,b,gradient_basis,smul_eq_mul,div_mul_cancel₀ _ hi]

theorem along {h : E → Point n} {x : E} (hd : DifferentiableAt ℝ h x)
    (he : ∀ᶠ y in 𝓝 x, h y ∈ F.cone) (v : E) : F.tangent (h x) (fderiv ℝ h x v) := by
  apply (F.tangent_iff ..).mpr
  have hh : (F.eqn ∘ h) =ᶠ[𝓝 x] (fun _ => 0) := he
  have hq := ((F.smooth_eqn.differentiable (by simp) (h x)).hasFDerivAt.restrictScalars ℝ).comp x hd.hasFDerivAt
  have hf := hq.fderiv.symm.trans (hh.fderiv_eq (𝕜 := ℝ))
  simpa using DFunLike.congr_fun hf v

theorem dependent (hc : F.clean) {h : E → Point n} {x : E} (hd : DifferentiableAt ℝ h x)
    (he : ∀ᶠ y in 𝓝 x, h y ∈ F.cone) {j : Fin (n+2)} (hj : ∀ᶠ y in 𝓝 x, h y j = 1)
    (v : Fin (n+1) → E) : ¬ LinearIndependent ℂ (fun i => fderiv ℝ h x (v i)) := by
  apply Sphere.tangent_dependent (F.constraints (h x) j)
    (F.submersion hc he.self_of_nhds hj.self_of_nhds) le_rfl
  intro i
  ext k
  fin_cases k
  · change fderiv ℝ h x (v i) j = 0
    have hv : (fun y => h y j) =ᶠ[𝓝 x] (fun _ => 1) := hj
    have hf := (fderiv_apply hd j).symm.trans (hv.fderiv_eq (𝕜 := ℝ))
    simpa using DFunLike.congr_fun hf (v i)
  · exact (F.tangent_iff ..).mp (F.along hd he _)

end Fiber

end Dim

end
end SharpPeriods.Cyclic
