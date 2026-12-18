module
public import CubicQuestion
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The physical-time solution on the singular polycycle -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace Speissegger.Cubic
open Question
set_option autoImplicit false

/-- Rational chart. The factor of two fixes the physical speed. -/
def loop (t : ℝ) : Plane :=
  (4*t/(1+4*t^2), 1-2/(1+4*t^2))

theorem loop_inv (t : ℝ) : (loop t).1 / (2*(1-(loop t).2)) = t := by
  dsimp [loop]
  rw [sub_sub_cancel]
  field_simp
  ring

theorem loop_injective : Injective loop :=
  (show LeftInverse (fun z : Plane => z.1/(2*(1-z.2))) loop from loop_inv).injective

theorem loop_circle (t : ℝ) : loop t ∈ circle := by
  change normSq (loop t) = 1
  dsimp [loop,normSq]
  field_simp
  ring

theorem loop_snd (t : ℝ) : (loop t).2 < 1 := by
  change 1 - 2/(1+4*t^2) < 1
  exact sub_lt_self 1 (by positivity)

theorem loop_range : range loop = circle \ {vertex} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t,rfl⟩
    refine ⟨loop_circle t,fun e => (loop_snd t).ne ?_⟩
    exact congrArg Prod.snd (mem_singleton_iff.mp e)
  rintro ⟨x,y⟩ ⟨h,hp⟩
  change x^2+y^2=1 at h
  have hn : 1-y ≠ 0 := by
    intro he
    have hy : y=1 := by linarith
    have hx : x=0 := by rw [hy] at h; nlinarith
    exact hp (by simp [vertex,hx,hy])
  let t := x/(2*(1-y))
  have he : 1+4*t^2 = 2/(1-y) := by
    unfold t
    field_simp
    nlinarith only [h]
  refine ⟨t,?_⟩
  unfold loop
  rw [he]
  apply Prod.ext <;> dsimp [t] <;> field_simp <;> ring

theorem loop_deriv (t : ℝ) : HasDerivAt loop (field true 0 (loop t)) t := by
  have hn : 1+4*t^2 ≠ 0 := by positivity
  have hi := hasDerivAt_id' t
  have hd := ((hi.pow 2).const_mul 4).const_add 1
  have hx := (hi.const_mul 4).div hd hn
  have hy := HasDerivAt.const_sub 1 ((hasDerivAt_const t (2:ℝ)).div hd hn)
  apply (hx.prodMk hy).congr_deriv
  apply Prod.ext <;> dsimp [field,loop,factor,Boundary.velocity] <;> field_simp <;> ring

theorem loop_regular (t : ℝ) : field true 0 (loop t) ≠ 0 := by
  have hpos : 0 < factor true 0 (loop t) := by
    have hn := sq_pos_of_neg (sub_neg.mpr (loop_snd t))
    change 0 < (loop t).1^2 + ((loop t).2-1)^2 + 0^2
    positivity
  apply smul_ne_zero hpos.ne'
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp [Boundary.velocity] at hx hy
  have h := loop_circle t
  change (loop t).1^2 + (loop t).2^2 = 1 at h
  simp [hx,hy] at h

theorem loop_tends (f : Filter ℝ) (hinv : Tendsto (fun t : ℝ => t⁻¹) f (𝓝 0))
    (hn : ∀ᶠ t in f, t ≠ 0) : Tendsto loop f (𝓝 vertex) := by
  let p := fun u : ℝ => (4*u/(u^2+4), 1 - 2*u^2/(u^2+4))
  have hc : ContinuousAt p 0 := by unfold p; fun_prop (disch := norm_num)
  have hz : p 0 = vertex := by norm_num [p,vertex]
  rw [← hz]
  apply (hc.tendsto.comp hinv).congr'
  filter_upwards [hn] with t ht
  apply Prod.ext <;> dsimp [p,loop] <;> field_simp

theorem homoclinic :
    vertex ∈ circle ∧ field true 0 vertex = 0 ∧
    ∃ γ : ℝ → Plane, Function.Injective γ ∧ range γ = circle \ {vertex} ∧
      (∀ t, HasDerivAt γ (field true 0 (γ t)) t ∧ field true 0 (γ t) ≠ 0) ∧
      Tendsto γ atTop (𝓝 vertex) ∧ Tendsto γ atBot (𝓝 vertex) := by
  refine ⟨by norm_num [vertex,circle,normSq],by simp [field,factor,vertex],
    loop,loop_injective,loop_range,fun t => ⟨loop_deriv t,loop_regular t⟩,?_,?_⟩
  · exact loop_tends atTop tendsto_inv_atTop_zero
      ((eventually_gt_atTop (0:ℝ)).mono fun _ h => h.ne')
  exact loop_tends atBot tendsto_inv_atBot_zero
    ((eventually_lt_atBot (0:ℝ)).mono fun _ h => h.ne)

end Speissegger.Cubic
