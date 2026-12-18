module
public import CubicTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Persistence of the reference half-turn on the chosen sections -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.Cubic
open Question
open Boundary (inlet outlet)
open FamilyQuestion (Segment)

theorem ref_hit (s : Bool) {δ h : ℝ} (hh : h ∈ Ioo 0 δ) :
    hit (field s 0) δ univ h h := by
  let R := 1+h
  let γ := fun t : ℝ => (R*cos t,R*sin t)
  have hp : 1 < R := by unfold R; linarith [hh.1]
  have he (t : ℝ) : normSq (γ t) = R^2 := by
    dsimp [normSq,γ]
    linear_combination R^2 * (sin_sq_add_cos_sq t)
  have hu (t : ℝ) : 1 < normSq (γ t) := by rw [he]; nlinarith
  have hd (t : ℝ) : HasDerivAt γ (Boundary.velocity 0 (γ t)) t := by
    apply (((hasDerivAt_cos t).const_mul R).prodMk ((hasDerivAt_sin t).const_mul R)).congr_deriv
    apply Prod.ext <;> dsimp [γ,Boundary.velocity] <;> ring
  have hn (t : ℝ) : Boundary.velocity 0 (γ t) ≠ 0 := by
    intro h₀
    have hx := congrArg Prod.fst h₀
    have hy := congrArg Prod.snd h₀
    simp [Boundary.velocity] at hx hy
    have hg := hu t
    norm_num [normSq,hx,hy] at hg
  have hseg : Segment (Boundary.velocity 0) (outlet '' Ioo 0 δ)ᶜ univ γ π := by
    refine ⟨pi_pos,fun t _ => hd t,fun t _ => hn t,?_,fun _ _ => mem_univ _⟩
    rintro t ht ⟨k,_,hk⟩
    have hpos := mul_pos (zero_lt_one.trans hp) (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
    exact hpos.ne' (congrArg Prod.snd hk.symm)
  have hf (t : ℝ) : 0 < factor s 0 (γ t) := by
    cases s
    · change 0 < 1 + normSq (γ t)
      linarith [hu t]
    have hg := hu t
    change 1 < (γ t).1^2 + (γ t).2^2 at hg
    change 0 < (γ t).1^2 + ((γ t).2-1)^2 + 0^2
    by_cases h₀ : (γ t).1 = 0
    · have h₁ : (γ t).2-1 ≠ 0 := by
        intro h₂
        have := sub_eq_zero.mp h₂
        norm_num [h₀,this] at hg
      positivity
    positivity
  obtain ⟨T,η,hη,hx,hy⟩ := changeSpeed (Y := field s 0) hseg
    (factor_cont s 0).continuousOn (fun t _ => hf t) (fun _ _ => rfl)
  refine ⟨hh,hh,T,η,hη,?_,?_⟩
  · simp [hx,γ,R,inlet]
  simp only [hy,γ,R,outlet,cos_pi,sin_pi,mul_zero,Prod.mk.injEq,and_true]
  ring

end Speissegger.Cubic
