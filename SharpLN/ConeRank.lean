module

public import SharpLN.ConeCharts

/-!
# Terminal rank loss

A tangent kernel vector in the terminal chart annihilates the cone
Jacobian. This implies vanishing for that integral, with no claim
about longer flags through the same stratum.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Sheets

open Set Function FiberDescent MeasureTheory

noncomputable section

variable {k j : ℕ} (hj : j ≤ k) (v : Fin j → E k)
    (g : E (k-j) → E k)

def onProduct (t : E k) : E k :=
  g (productEquiv hj t).2 + rays v (productEquiv hj t).1

theorem deficient (t : E k) (T : E (k-j) →L[ℝ] E k)
    (ht : HasFDerivAt g T (productEquiv hj t).2) (hT : ¬ Injective T) :
    (fderiv ℝ (onProduct hj v g) t).det = 0 := by
  let W := productEquiv hj
  let R := (ContinuousLinearMap.fst ℝ (Fin j → ℝ) (E (k-j))).comp W.toContinuousLinearMap
  let Z := (ContinuousLinearMap.snd ℝ (Fin j → ℝ) (E (k-j))).comp W.toContinuousLinearMap
  let A := T.comp Z + (rays v).comp R
  have hd : HasFDerivAt (onProduct hj v g) A t :=
    (ht.comp t Z.hasFDerivAt).add ((rays v).comp R).hasFDerivAt
  rw [hd.fderiv]
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hker
  apply hT
  intro a b he
  have hin : Injective A := LinearMap.ker_eq_bot.mp hker
  have value (z : E (k-j)) : A (W.symm (0,z)) = T z := by
    simp [A, Z, R]
  have h : W.symm (0,a) = W.symm (0,b) := hin (by rw [value, value, he])
  exact congrArg Prod.snd (W.symm.injective h)

/-- For a differential factored through a rank-deficient tangent
map, the constant rays cannot restore full rank. -/
theorem deficient_integral {q : ℕ} {S : Set (E k)} (hs : MeasurableSet S)
    (h : ∀ t ∈ S, ∃ (U : E q →L[ℝ] E k) (B : E (k-j) →L[ℝ] E q),
      HasFDerivAt g (U.comp B) (productEquiv hj t).2 ∧ ¬ Injective B)
    (φ : E k → ℝ) :
    ∫ t in S, (fderiv ℝ (onProduct hj v g) t).det * φ (onProduct hj v g t) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hs] with t ht
  obtain ⟨U, B, hd, hb⟩ := h t ht
  have hn : ¬ Injective (U.comp B) := fun hi => hb (fun _ _ he => hi (congrArg U he))
  rw [deficient hj v g t _ hd hn, zero_mul]
  rfl

end
end SharpLN.Sheets
