module

public import SharpLN.SmoothArrangement
public import SharpLN.SmoothDirectionChoices
import SharpLN.ConeCharts

@[expose] public section

/-!
# Orthogonal coordinates for the word projection

An orthonormal basis of the perpendicular complement
turns each prescribed projected inequality into the
angle condition for a lower dimensional child.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Degree
open scoped InnerProductSpace

noncomputable section

set_option autoImplicit false

variable {m q k n D d : ℕ} {ι : Type} [DecidableEq ι]
  {p : Piece m k} {b η : ℝ} {c : Presentation q b η D p} {P : Patch m d}
  {f : ι → Pol m} {age : ι → ℕ} {v : Finset ι → Finset ι → E k} {l : E k →L[ℝ] ℝ}

theorem orthogonal_coordinates (W : Submodule ℝ (E k)) (hn : Module.finrank ℝ W = n) :
    ∃ L : E k →L[ℝ] E (k-n), ∀ y, ‖L y‖ = ‖Wᗮ.starProjection y‖ := by
  have he := W.finrank_add_finrank_orthogonal
  have hd : Module.finrank ℝ Wᗮ = k - n := by
    rw [hn,show Module.finrank ℝ (E k) = k by simp [E]] at he
    omega
  let B := (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hd)
  let L := B.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp Wᗮ.orthogonalProjectionOnto
  exact ⟨L,fun y => B.repr.norm_map _⟩

theorem DirectionChoices.words (H : DirectionChoices c P f age v l) : WordChoices c P f age v l := by
  rintro n hn hk u ⟨x,hx,hx'⟩
  obtain ⟨hi,hpos,_⟩ := H n hn hk u x hx hx'
  let W := Submodule.span ℝ (range (u.ray v))
  have hw : Module.finrank ℝ W = n := (finrank_span_eq_card hi).trans (Fintype.card_fin n)
  obtain ⟨L,hL⟩ := orthogonal_coordinates W hw
  have hc (y) : ‖L y‖ ≤ ‖y‖ := (hL y).le.trans (Wᗮ.norm_starProjection_apply_le y)
  have hz (t) : L (u.rays v t) = 0 := by
    have ht : u.rays v t ∈ W := by
      change Sheets.rays (u.ray v) t ∈ W
      rw [Sheets.rays_apply]
      exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span (mem_range_self i))
    apply norm_eq_zero.mp
    rw [hL,Submodule.starProjection_orthogonal_apply_eq_zero ht,norm_zero]
  refine ⟨⟨⟨L,hc,hz,Sheets.injective_rays (u.ray v) hi,?_⟩⟩,hpos⟩
  intro y hy hy' w hw' he
  rw [hL]
  exact (H n hn hk u y hy hy').2.2 w hw' he

theorem WordChoices.normalized (H : WordChoices c P f age v l) (hk : 0 < k) :
    ∃ (t : E k →L[ℝ] ℝ) (e : E k), t e = 1 ∧ WordChoices c P f age v t := by
  by_cases h : ∃ w, l w ≠ 0
  · obtain ⟨w,hw⟩ := h
    exact ⟨l,(l w)⁻¹ • w,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hw],H⟩
  push Not at h
  let i : Fin k := ⟨0,hk⟩
  refine ⟨EuclideanSpace.proj i,EuclideanSpace.single i 1,by simp,?_⟩
  intro n hn hn' u hu
  have he := (H n hn hn' u hu).2 ⟨0,hn⟩
  rw [h] at he
  norm_num at he

end
end SharpLN.SmoothSA
