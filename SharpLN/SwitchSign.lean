module

public import SharpLN.CutSwitch

/-!
# The two orders of incidence have opposite signs
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Word

open Function

noncomputable section

variable {I X E : Type*} [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {age : I → ℕ} {n : ℕ} (u : Word age n) (H : I → X → ℝ) (q : E → X)
  (i j : Fin n) (h : j.val = i.val + 1)

theorem reverse_cuts (ha : i.val < age (u.pick j)) (x : X) (k : Fin n) :
    (u.reverseSign i j ha).cuts H x k = if k = j then -u.cuts H x k else u.cuts H x k := by
  unfold cuts signed
  by_cases hk : k = j
  · subst k
    by_cases h : u.pick j ∈ u.neg <;> simp [reverseSign,toggle_mem,h]
  · simp [reverseSign,toggle_mem,hk,u.unique.ne hk]

private theorem row_diff {F : E → Params n} {x : E} (hd : DifferentiableAt ℝ F x) (i) (v : E) :
    fderiv ℝ F x v i = fderiv ℝ (fun z => F z i) x v :=
  (DFunLike.congr_fun ((ContinuousLinearMap.proj i : Params n →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv v).symm

theorem switch_sign (V : Params n →L[ℝ] E) {x : E}
    (hd : DifferentiableAt ℝ (u.cuts H ∘ q) x)
    (hd' : DifferentiableAt ℝ ((u.switch i j h).cuts H ∘ q) x) :
    (cutMatrix (fderiv ℝ ((u.switch i j h).cuts H ∘ q) x) V).det =
      -(cutMatrix (fderiv ℝ (u.cuts H ∘ q) x) V).det := by
  let M := cutMatrix (fderiv ℝ (u.cuts H ∘ q) x) V
  let N := cutMatrix (fderiv ℝ ((u.switch i j h).cuts H ∘ q) x) V
  change N.det = -M.det
  have he (a b) : N a b = fderiv ℝ (fun z => (u.switch i j h).cuts H (q z) a) x (V (axis b)) :=
    row_diff hd' a _
  have he' (a b) : M a b = fderiv ℝ (fun z => u.cuts H (q z) a) x (V (axis b)) := row_diff hd a _
  by_cases ha : age (u.pick j) ≤ i.val
  · have hm : N = M.submatrix (Equiv.swap i j) id := by
      ext a b
      change N a b = M (Equiv.swap i j a) b
      rw [he,he',switch,dite_eq_left ha]
      rfl
    rw [hm,Matrix.det_permute,Equiv.Perm.sign_swap (by omega : i ≠ j)]
    simp
  · have hm : N = M.updateRow j ((-1 : ℝ) • M j) := by
      ext a b
      rw [he,switch,dite_eq_right ha]
      simp only [reverse_cuts]
      by_cases hj : a = j
      · subst a
        have hh : DifferentiableAt ℝ (fun z => u.cuts H (q z) j) x :=
          (ContinuousLinearMap.proj j : Params n →L[ℝ] ℝ).differentiableAt.comp x hd
        simp only [↓reduceIte,Matrix.updateRow_self,neg_one_smul,Pi.neg_apply,he']
        exact DFunLike.congr_fun hh.hasFDerivAt.neg.fderiv _
      · simp [hj,he']
    rw [hm,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]
    simp

end

end SharpLN.FiberDescent.Degree.Word
