module

public import SharpLN.OrdinaryHorizontal
public import SharpLN.OrdinaryTravel

@[expose] public section

/-!
# Transversality in the ambient real space

The derivative of a system of polynomial tests on the
graph restricts the ambient derivative to the horizontal
space. If this restriction is injective, the contact form
has trivial kernel on every subspace tangent to the test zeros.
-/

namespace SharpLN.Ordinary.LocalGraph

open AnnularRecursion Function

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B)

theorem emb_diff {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) :
    DifferentiableAt ℝ H.emb x := by
  refine differentiableAt_pi.mpr ?_
  rintro (j | k)
  · exact (hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt
  · exact differentiableAt_pi.mp ((H.smooth x (Metric.ball_subset_closedBall hx) 1).differentiableAt
      (by norm_num)) k

theorem emb_single {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) (j : I) :
    fderiv ℝ H.emb x (Pi.single j 1) = H.horizontal (H.emb x) j := by
  funext u
  have h := DFunLike.congr_fun (fderiv_apply (H.emb_diff hx) u) (Pi.single j 1)
  change fderiv ℝ (fun z => H.emb z u) x (Pi.single j 1) = fderiv ℝ H.emb x (Pi.single j 1) u at h
  rw [← h]
  rcases u with k | k
  · change fderiv ℝ (fun z => z k) x (Pi.single j 1) = _
    rw [(hasFDerivAt_apply (𝕜 := ℝ) k x).fderiv]
    rfl
  · exact H.deriv x (Metric.ball_subset_closedBall hx) j k

def frame (z : I ⊕ J → ℝ) (w : I → ℝ) := ∑ j, w j • H.horizontal z j

theorem emb_deriv {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) (w : I → ℝ) :
    fderiv ℝ H.emb x w = H.frame (H.emb x) w := by
  have he : w = ∑ j, w j • Pi.single j 1 := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => arg 2; rw [he]
  simp only [frame, map_sum, map_smul, H.emb_single hx]

def restriction (Q : I → Pol I J) (z : I ⊕ J → ℝ) (w : I → ℝ) (j : I) :=
  gradient (Q j) z (H.frame z w)

theorem restriction_emb (Q : I → Pol I J) {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) :
    H.restriction Q (H.emb x) = fderiv ℝ (H.eval Q) x := by
  have h (j : I) := (polynomial_deriv (Q j) (H.emb x)).comp x (H.emb_diff hx).hasFDerivAt
  have hd : DifferentiableAt ℝ (H.eval Q) x := differentiableAt_pi.mpr fun j => (h j).differentiableAt
  funext w j
  have he := DFunLike.congr_fun (fderiv_apply hd j) w
  have hk := DFunLike.congr_fun (h j).fderiv w
  exact (congrArg (gradient (Q j) (H.emb x)) (H.emb_deriv hx w).symm).trans (hk.symm.trans he)

theorem contact_kernel {Q : I → Pol I J} {z v : I ⊕ J → ℝ}
    (hr : Injective (H.restriction Q z)) (hv : ∀ j, gradient (Q j) z v = 0)
    (hc : H.contact z v = 0) : v = 0 := by
  have he : v = H.frame z (v ∘ Sum.inl) := by
    have h : vertical (I := I) (0 : J → ℝ) = 0 := by funext k; cases k <;> rfl
    have hd := H.decompose z v
    rw [hc, h, add_zero] at hd
    exact hd
  have hz : H.frame z 0 = 0 := by simp [frame]
  have h : v ∘ Sum.inl = 0 := by
    refine hr (funext fun j => ?_)
    rw [restriction, restriction, ← he, hz, map_zero]
    exact hv j
  rw [he, h, hz]

end
end SharpLN.Ordinary.LocalGraph
