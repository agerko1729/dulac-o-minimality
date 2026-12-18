import Short.TilingLocal
import Mathlib.Analysis.Convex.Basic

noncomputable section
open Set Metric
namespace Short.Kneser
variable {L : ℂ}

theorem IsUpperFixed.im_upper (h : IsUpperFixed L) {z : ℂ} (hz : z ∈ initialRegion L) :
    z.im < L.im := by
  by_contra! hn
  have hsq := pow_le_pow_left₀ (norm_nonneg z) hz.2.1 2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  have hr := h.re.pos
  have hi := h.pos
  have he := hz.1
  apply hz.2.2.1
  apply Complex.ext <;> nlinarith

theorem IsUpperFixed.convex (h : IsUpperFixed L) : Convex ℝ (initialRegion L) := by
  have eqn : initialRegion L =
      (Complex.re ⁻¹' Ici L.re ∩ closedBall 0 ‖L‖) ∩ Complex.im ⁻¹' Ioo (-L.im) L.im := by
    ext z
    constructor
    · intro hz
      have h' := h.im_upper (star_mem_initialRegion hz)
      change -z.im < L.im at h'
      exact ⟨⟨hz.1,mem_closedBall_zero_iff.mpr hz.2.1⟩,by linarith,h.im_upper hz⟩
    · rintro ⟨⟨hr,hn⟩,h1,h2⟩
      exact ⟨hr,mem_closedBall_zero_iff.mp hn,
        fun e => h2.ne (congrArg Complex.im e), fun e => h1.ne' (congrArg Complex.im e)⟩
  rw [eqn]
  exact (((convex_Ici L.re).linear_preimage Complex.reCLM.toLinearMap).inter
    (convex_closedBall _ _)).inter ((convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap)

theorem seam_convex (a : ℝ) : Convex ℝ {z ∈ tile a | z.re = a} := by
  have eqn : {z ∈ tile a | z.re = a} =
      Complex.re ⁻¹' {a} ∩ ball 0 (Real.exp a) := by
    ext z
    simp only [tile, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨_,h⟩,he⟩; exact ⟨he,h⟩
    · rintro ⟨he,h⟩; exact ⟨⟨he.ge,h⟩,he⟩
  rw [eqn]
  exact ((convex_singleton a).linear_preimage Complex.reCLM.toLinearMap).inter (convex_ball _ _)

theorem IsUpperFixed.mem_real_left (h : IsUpperFixed L) : (L.re : ℂ) ∈ tile L.re :=
  h.re.mem_real ⟨le_rfl, by linarith [Real.add_one_le_exp L.re]⟩

end Short.Kneser
