module

public import SharpLN.CoordinateMinors
public import SharpLN.SmoothSemialgebraic

@[expose] public section

/-!
# Completing surjective equations by coordinate projections

On the kernel of the constraint differential, the matrix
has full column rank. One minor supplies the additional
coordinates needed by the inverse function theorem.
-/

namespace SharpLN.SmoothSA

open FiberDescent Function Minors

noncomputable section

set_option autoImplicit false

variable {m q r k : ℕ}

theorem select_projection (V : E k →L[ℝ] E q) (hv : Injective V) :
    ∃ s : Fin k → Fin q, Injective ((projection s).comp V) := by
  obtain ⟨u,hu⟩ := V.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  let U := u.toContinuousLinearMap
  have he : (U.comp V).toLinearMap = LinearMap.id := hu
  have hd : (U.comp V).det ≠ 0 := by
    intro h
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp h (by rw [he, LinearMap.ker_id])
  obtain ⟨s,hs⟩ := Minors.select U V (C := coeff U + 1) (by linarith) hd
  have h : ((projection s).comp V).det ≠ 0 := by
    intro h
    rw [h,abs_zero,mul_zero] at hs
    exact (abs_nonneg _).not_gt hs
  exact ⟨s,LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h))⟩

variable (A : E m →L[ℝ] Space r) (B : E m →L[ℝ] E q)

theorem complete_rank (hs : Surjective A) (hr : ∀ v, A v = 0 → B v = 0 → v = 0)
    (hd : r+k = m) : k ≤ q ∧ ∃ s : Fin k → Fin q, Injective (A.prod ((projection s).comp B)) := by
  have ha : A.range = ⊤ := LinearMap.range_eq_top.mpr hs
  have hn := A.toLinearMap.finrank_range_add_finrank_ker
  rw [ha, finrank_top] at hn
  have hk : Module.finrank ℝ (E k) = Module.finrank ℝ A.ker := by
    have h' : r + Module.finrank ℝ A.ker = m := by simpa [Space,E] using hn
    rw [show Module.finrank ℝ (E k) = k by simp [E]]
    omega
  let e := (LinearEquiv.ofFinrankEq (E k) A.ker hk).toContinuousLinearEquiv
  let U := A.ker.subtypeL.comp e.toContinuousLinearMap
  let V := B.comp U
  have hi : Injective V := by
    intro u v huv
    apply e.injective
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hu' (w : E k) : A (e w).val = 0 := (e w).prop
    refine hr _ (by rw [map_sub,hu',hu',sub_zero]) ?_
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr huv)
  have hq := LinearMap.finrank_le_finrank_of_injective (f := V.toLinearMap) hi
  obtain ⟨s,hs'⟩ := select_projection V hi
  refine ⟨by simpa [E] using hq,s,?_⟩
  intro u v huv
  have h₁ : A (u-v) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.fst huv))
  have h₂ : (projection s).comp B (u-v) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.snd huv))
  let w : A.ker := ⟨u-v,h₁⟩
  have hw : U (e.symm w) = u-v := by simp [U,w]
  have h₃ : e.symm w = 0 := hs' (by simpa [V,hw] using h₂)
  exact sub_eq_zero.mp (hw.symm.trans (by rw [h₃,map_zero]))

theorem complete_bijective (s : Fin k → Fin q) (hd : r+k = m)
    (hi : Injective (A.prod ((projection s).comp B))) : Bijective (A.prod ((projection s).comp B)) := by
  have h : Module.finrank ℝ (E m) = Module.finrank ℝ (Space r × E k) := by simpa [Space,E] using hd.symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A.prod ((projection s).comp B)).toLinearMap) h).mp hi⟩

end
end SharpLN.SmoothSA
