module

public import SharpLN.MultiScale
public import SharpLN.ChartBounds
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# Uniform counts on an expanded product

A target shift changes only the constant test coefficients.
Pullback along the dilation preserves test degree and
nonsingularity, even with punctured Euler factors.
-/

namespace SharpLN.Annular.Multiplicity

open Set Function SharpLN.Annular.Dilation

noncomputable section

set_option autoImplicit false

variable {n B d m : ℕ} {l : ℝ} {A : Product (Fin n)}
  (G : Chain A l m B) (T : Tests (Fin n) m d)

include G in
theorem expanded_subset : A.P (ratio (buffer B)) ⊆ A.P l :=
  (A.P_subset_K _).trans (A.K_subset_P ((Real.exp_lt_exp.mpr
    (half_lt_self (buffer_pos B))).trans_le (buffer_le G)))

def shiftTests (y : Fin n → ℂ) : Tests (Fin n) (n+m) d where
  test j := FrameChart.subst (chartAt G).right (T.test j) - MvPolynomial.C (y j)
  degree_le j := (MvPolynomial.totalDegree_sub_C_le _ _).trans
    ((FrameChart.degree_subst_le _ _).trans (T.degree_le j))

theorem shiftTests_apply (y : Fin n → ℂ) :
    ((chartAt G).pull G.framed).system (shiftTests G T y) =
      fun z => G.system T (scale (buffer B) z) - y := by
  funext z i
  unfold Chain.system shiftTests
  simp only [onGraph,map_sub,MvPolynomial.eval_C,Pi.sub_apply]
  exact congrArg (fun u => u-y i) ((chartAt G).pull_output G.framed (T.test i) z)

theorem smaller_regular (y x : Fin n → ℂ) (hx : x ∈ A.P (ratio (buffer B)))
    (hz : G.system T x = y) (hi : Injective (fderiv ℂ (G.system T) x)) :
    ((chartAt G).pull G.framed).IsRegularZero (shiftTests G T y) (smaller (buffer B) x) := by
  let h := buffer B
  let z := smaller h x
  let c := (ratio h : ℂ)
  have hc : c ≠ 0 := by unfold c ratio; exact_mod_cast (Real.exp_ne_zero _)
  have he : scale h z = x := scale_smaller h x
  have hf := (G.system_diff T (expanded_subset G hx)).hasFDerivAt
  have ht : HasFDerivAt (scale h) (c • ContinuousLinearMap.id ℂ (Fin n → ℂ)) z :=
    (hasFDerivAt_id (𝕜 := ℂ) z).const_smul c
  have hh := ((he.symm ▸ hf).comp z ht).sub_const y
  unfold Chain.IsRegularZero
  rw [shiftTests_apply]
  refine ⟨smaller_maps h (buffer_pos B) hx,by simp only [scale_smaller,hz,sub_self],?_⟩
  change Bijective (fderiv ℂ (fun w => (G.system T ∘ scale h) w - y) z)
  rw [hh.fderiv,he]
  have hj : Injective ((fderiv ℂ (G.system T) x).comp (c • ContinuousLinearMap.id ℂ (Fin n → ℂ))) :=
    fun _ _ hh => smul_right_injective _ hc (hi hh)
  exact ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩

theorem expanded_count {E : ℕ → ℕ} (h : ProductEstimate E) (y : Fin n → ℂ) (s : Finset (Fin n → ℂ))
    (hs : ∀ x ∈ s, x ∈ A.P (ratio (buffer B)) ∧ G.system T x = y ∧ Injective (fderiv ℂ (G.system T) x)) :
    s.card ≤ (d+2)^E (budget B) := by
  classical
  let f : (Fin n → ℂ) → (Fin n → ℂ) := smaller (buffer B)
  have hi : Injective f := Function.LeftInverse.injective (scale_smaller (buffer B))
  let Q := (chartAt G).pull G.framed
  have hz : ∀ z ∈ s.image f, Q.IsRegularZero (shiftTests G T y) z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact smaller_regular G T y x (hs x hx).1 (hs x hx).2.1 (hs x hx).2.2
  have hr := h _ _ _ _ _ (.mk Q (shiftTests G T y) (s.image f) hz)
  rw [Finset.card_image_of_injective _ hi] at hr
  unfold budget
  exact_mod_cast hr

end
end SharpLN.Annular.Multiplicity
