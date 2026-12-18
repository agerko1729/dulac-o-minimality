module

public import SharpLN.RankSlice

@[expose] public section

/-!
# Projecting a family of ranges onto its initial range

Close to a given linear map, its rank cannot drop.
If it also cannot increase, projection onto its original
range controls the norm of every vector in the moving range.
-/

namespace SharpLN.Presentation.RankSlice

open Module Set Filter Function
open scoped Topology

set_option autoImplicit false

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem controls_range (A : E →L[ℝ] F) (B : F →L[ℝ] E) (hb : ∀ v, A (B (A v)) = A v) :
    ∀ᶠ T in 𝓝 A, finrank ℝ T.range ≤ finrank ℝ A.range →
      ∀ v, ‖T v‖ ≤ 4*‖A (B (T v))‖ := by
  let P := A.comp B
  have he (v : A.range) : A (B v) = v := by
    obtain ⟨x,hx⟩ := v.property
    rw [← hx]
    exact hb x
  have hc : Continuous (fun T : E →L[ℝ] F => (T-A).comp B) := by fun_prop
  have hp : Continuous (fun T : E →L[ℝ] F => P.comp ((T-A).comp B)) := by fun_prop
  have h₁ : ∀ᶠ T in 𝓝 A, ‖(T-A).comp B‖ < 1 := hc.norm.continuousAt.eventually_lt
    continuousAt_const (by simp)
  have h₂ : ∀ᶠ T in 𝓝 A, ‖P.comp ((T-A).comp B)‖ < 1/2 := hp.norm.continuousAt.eventually_lt
    continuousAt_const (by simp)
  filter_upwards [h₁,h₂] with T h₁ h₂ hr
  let Q := T.toLinearMap.rangeRestrict.comp (B.toLinearMap.domRestrict A.range)
  have hu (v : A.range) : ‖T (B v)‖ ≤ 2*‖(v : F)‖ := by
    have hh := (((T-A).comp B).le_opNorm v.val).trans
      (mul_le_mul_of_nonneg_right h₁.le (norm_nonneg v.val))
    simp only [ContinuousLinearMap.comp_apply,sub_apply,one_mul,he] at hh
    linarith [norm_sub_norm_le (T (B v.val)) v.val]
  have hv (v : A.range) : ‖(v : F)‖ ≤ 2*‖P (T (B v))‖ := by
    have hh := ((P.comp ((T-A).comp B)).le_opNorm v.val).trans
      (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg v.val))
    have hv' : P v.val = v.val := he v
    simp only [ContinuousLinearMap.comp_apply,sub_apply,map_sub,he,hv'] at hh
    rw [norm_sub_rev] at hh
    linarith [norm_sub_norm_le v.val (P (T (B v.val)))]
  have hi : Injective Q := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v h
    have hq : T (B v.val) = 0 := congrArg Subtype.val h
    have hz := hv v
    rw [hq,map_zero,norm_zero,mul_zero] at hz
    exact Subtype.ext (norm_le_zero_iff.mp hz)
  have heq := (LinearMap.finrank_le_finrank_of_injective hi).antisymm hr
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  intro x
  obtain ⟨v,hx⟩ := hs (T.toLinearMap.rangeRestrict x)
  have hx' : T (B v.val) = T x := congrArg Subtype.val hx
  change ‖T x‖ ≤ 4*‖P (T x)‖
  rw [← hx']
  linarith [hu v,hv v]

end

end SharpLN.Presentation.RankSlice
