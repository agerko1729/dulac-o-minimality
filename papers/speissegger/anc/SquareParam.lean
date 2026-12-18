module
public import SquareStatement
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

/-- Centred coordinates take the Hamiltonian level to a circle by
    (x,y) ↦ (x,y√(1-x²)). -/
def loc (x y : ℝ) : Plane := ((1+x)/2,(1+y)/2)
def rad (h : ℝ) := Real.sqrt (1-16*h)
def A (h t : ℝ) := rad h * Real.cos t
def B (h t : ℝ) := rad h * Real.sin t
def D (h t : ℝ) := Real.sqrt (1 - (A h t)^2)
def Y (h t : ℝ) := B h t / D h t
def path (h t : ℝ) := loc (A h t) (Y h t)

theorem H_loc (x y : ℝ) : 16*H (loc x y) = (1-x^2)*(1-y^2) := by
  dsimp [H,f,loc]; ring

theorem V_loc (x y : ℝ) : velocity (loc x y) = (-y*(1-x^2)/4,x*(1-y^2)/4) := by
  apply Prod.ext <;> dsimp [velocity,gradient,f,loc] <;> ring

variable {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/16))
include hh
theorem rad_pos : 0 < rad h := Real.sqrt_pos.mpr (by linarith [hh.2])
theorem rad_sq : (rad h)^2 = 1-16*h := Real.sq_sqrt (by linarith [hh.2])
theorem AB (t : ℝ) : (A h t)^2 + (B h t)^2 = 1-16*h := by
  rw [A,B,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,rad_sq hh]

theorem Dbase (t : ℝ) : 0 < 1-(A h t)^2 := by nlinarith [AB hh t,hh.1,sq_nonneg (B h t)]
theorem D_pos (t : ℝ) : 0 < D h t := Real.sqrt_pos.mpr (Dbase hh t)
theorem D_sq (t : ℝ) : (D h t)^2 = 1-(A h t)^2 := Real.sq_sqrt (Dbase hh t).le
theorem YD (t : ℝ) : Y h t * D h t = B h t := div_mul_cancel₀ _ (D_pos hh t).ne'

theorem path_mem (t : ℝ) : path h t ∈ level h := by
  have eq : 16*H (path h t) = 16*h := by
    rw [path,H_loc,← D_sq hh]
    calc
      _ = (D h t)^2 - (Y h t * D h t)^2 := by ring
      _ = 16*h := by rw [YD hh, D_sq hh]; linarith [AB hh t]
  have hx := Dbase hh t
  have hy : 0 < 1 - (Y h t)^2 := by
    rw [path,H_loc] at eq
    exact pos_of_mul_pos_right (by rw [eq]; exact mul_pos (by norm_num) hh.1) hx.le
  have inside (x : ℝ) (hs : 0 < 1-x^2) : (1+x)/2 ∈ Ioo (0:ℝ) 1 := by
    constructor <;> nlinarith
  exact ⟨⟨inside _ hx,inside _ hy⟩,by linarith⟩

theorem path_range : range (path h) = level h := by
  refine Subset.antisymm (by rintro _ ⟨t,rfl⟩; exact path_mem hh t) ?_
  intro p hp
  have hpx : p.1 ∈ Ioo (0:ℝ) 1 := hp.1.1
  let x := 2*p.1-1
  let y := 2*p.2-1
  have he : loc x y = p := by apply Prod.ext <;> dsimp [loc,x,y] <;> ring
  have hu : 0 < 1-x^2 := by
    dsimp [x]
    nlinarith [mul_pos hpx.1 (sub_pos.mpr hpx.2)]
  let d := Real.sqrt (1-x^2)
  have hd : 0 < d := Real.sqrt_pos.mpr hu
  have hd' : d^2 = 1-x^2 := Real.sq_sqrt hu.le
  let z : ℂ := ⟨x,y*d⟩
  have hz : ‖z‖ = rad h := by
    have key := H_loc x y
    rw [he,hp.2] at key
    have heq : ‖z‖^2 = (rad h)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,rad_sq hh]
      change x*x+(y*d)*(y*d) = _
      rw [← pow_two (y*d),mul_pow,hd']
      linarith
    nlinarith [norm_nonneg z,rad_pos hh]
  have ha : A h z.arg = x := by rw [A,← hz,Complex.norm_mul_cos_arg]
  have hb : B h z.arg = y*d := by rw [B,← hz,Complex.norm_mul_sin_arg]
  have hd'' : D h z.arg = d := by rw [D,ha]
  exact ⟨z.arg,by rw [path,ha,Y,hb,hd'',mul_div_cancel_right₀ _ hd.ne',he]⟩

theorem path_nonconstant : path h 0 ≠ path h Real.pi := by
  intro he
  have hx := congrArg Prod.fst he
  simp [path,loc,A] at hx
  linarith [rad_pos hh]

end Speissegger.Square
