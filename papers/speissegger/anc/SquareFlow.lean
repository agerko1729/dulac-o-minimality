module
public import SquareStatement
public import SquareParam
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Dulac.TimeChange.Clock
public import Dulac.Dynamics.Transitions

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Square
open Question CycleQuestion
set_option autoImplicit false

variable {h : ℝ} (hh : h ∈ Ioo (0:ℝ) (1/16))
include hh

private theorem field_path (t : ℝ) : unfoldField h (path h t) = velocity (path h t) := by
  simp [unfoldField, (path_mem hh t).2]

/-- The angular parametrization has a positive periodic speed factor. -/
theorem path_deriv (t : ℝ) :
    HasDerivAt (path h) ((2 / D h t) • unfoldField h (path h t)) t := by
  have da : HasDerivAt (A h) (-B h t) t :=
    ((Real.hasDerivAt_cos t).const_mul (rad h)).congr_deriv (by simp [B])
  have db : HasDerivAt (B h) (A h t) t := (Real.hasDerivAt_sin t).const_mul (rad h)
  have hd := (D_pos hh t).ne'
  have dd : HasDerivAt (D h) (A h t * Y h t) t := by
    apply (((hasDerivAt_const t (1:ℝ)).sub (da.pow 2)).sqrt (Dbase hh t).ne').congr_deriv
    simp [Y,D]; ring
  have dy : HasDerivAt (Y h) (A h t * (1 - (Y h t)^2) / D h t) t := by
    apply (db.div dd hd).congr_deriv
    rw [← YD hh]
    field_simp
  rw [field_path hh,show velocity (path h t) = _ from V_loc (A h t) (Y h t)]
  apply (((da.const_add 1).div_const 2).prodMk ((dy.const_add 1).div_const 2)).congr_deriv
  apply Prod.ext
  · change -B h t / 2 = 2 / D h t * (-Y h t * (1 - (A h t)^2) / 4)
    rw [← D_sq hh,← YD hh]
    field_simp
    ring
  · dsimp
    ring

theorem level_periodic : Dulac.IsPeriodicOrbit (unfoldField h) (level h) := by
  let v := fun t => 2 / D h t
  have hv (t) : 0 < v t := div_pos (by norm_num) (D_pos hh t)
  have hc : Continuous v := by
    have hD : Continuous (D h) := by unfold D A; fun_prop
    exact continuous_const.div hD (fun t => (D_pos hh t).ne')
  have hvp : Function.Periodic v (2*Real.pi) := by intro t; simp [v,D,A,Real.cos_periodic t]
  have hp : Function.Periodic (path h) (2*Real.pi) := by
    intro t
    simp [path,Y,D,B,A,Real.cos_periodic t,Real.sin_periodic t]
  obtain ⟨g,hg,hd,S,_,hper⟩ := Dulac.periodic_clock hc Real.two_pi_pos hvp (fun t => (hv t).ne')
  have hS : 0 < S := by
    have hm := strictMono_of_hasDerivAt_pos hd (fun t => inv_pos.mpr (hv _))
    apply hm.lt_iff_lt.mp
    simpa using (show g 0 < g (0 + S) from by rw [hper]; linarith [Real.two_pi_pos])
  refine ⟨path h ∘ g,fun t => ?_,⟨S,hS,fun t => ?_⟩,?_,?_⟩
  · have he : HasDerivAt (path h) (v (g t) • unfoldField h (path h (g t))) (g t) := path_deriv hh _
    simpa only [Function.comp_apply,smul_smul,inv_mul_cancel₀ (hv _).ne',one_smul] using he.scomp t (hd t)
  · simp only [Function.comp_apply,hper,hp (g t)]
  · obtain ⟨s,hs⟩ := hg 0
    obtain ⟨t,ht⟩ := hg Real.pi
    exact ⟨s,t,by simpa [hs,ht] using path_nonconstant hh⟩
  rw [range_comp,hg.range_eq,image_univ,path_range hh]

end Speissegger.Square
