module

public import SharpLN.OrdinaryPieces
public import SharpLN.OrdinaryPrice

@[expose] public section

/-!
# Applying the real fiber bound to one graph box

Embed each regular zero into the same fiber of the return map.
The determinant test ensures full rank of the contact form on
every possible tangent direction of the resulting algebraic tests.
-/

namespace SharpLN.Ordinary.LocalGraph

open Set Function FiberDescent

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {a : I → ℝ} {B D d : ℕ} (H : LocalGraph I J a B)

omit [DecidableEq J] in
include H in
theorem dim_bound : Fintype.card (I ⊕ J) ≤ 4*B := by
  have := H.dim_base
  have := H.dim_fiber
  rw [Fintype.card_sum]
  omega

variable {K : Set (I ⊕ J → ℝ)} (hK : H.Supported (tolerance B) K D)

def ambient (d : ℕ) : Ambient H.bundle (charge B D d) (2*B / (tolerance B+1 : ℝ)) where
  K := fromE (I ⊕ J) ⁻¹' K
  compact := compact_E _ hK.1
  cost := budget_mono (budget_E _ hK.2.1) (by unfold charge; omega)
  costP := by
    refine budget_mono (bundle_budget H.bundle (budget_E _ hK.2.1) H.bundle_degree) ?_
    have := Nat.mul_le_mul H.dim_fiber H.dim_bound
    unfold charge
    omega
  H := H.returnMap (tolerance B)
  A := H.fiberD (tolerance B)
  smooth := fun _ hx => H.return_smooth _ (hK.2.2.1 hx)
  deriv := fun _ hx => H.return_deriv _ (hK.2.2.1 hx) (hK.2.2.2.1 _ hx)
  close := fun _ hx => H.fiberD_close _ (hK.2.2.1 hx)

variable (Q : I → Pol I J)

theorem transverse_rank : FullRank H.bundle (fromE (I ⊕ J) ⁻¹' (K ∩ H.transverse Q)) := by
  intro z hz v hv he
  rw [H.bundle_eval] at he
  have hb : H.contact (fromE _ z) (fromE _ v) = 0 := by
    simpa using congrArg (fromE J) he
  have hd (i : I) : gradient (Q i) (fromE _ z) (fromE _ v) = 0 := by
    have h := (polynomial_deriv (Q i) (fromE _ z)).comp z (fromE (I ⊕ J)).hasFDerivAt
    have h' := hv _ h.differentiableAt fun _ hx => hx.2.1 i
    rw [h.fderiv] at h'
    exact h'
  have h := H.contact_kernel hz.2.2 hd hb
  simpa using congrArg (intoE (I ⊕ J)) h

include hK in
theorem sample_bound {e : ℕ → ℕ} (he : AmbientBound e) (hd : ∀ i, (Q i).totalDegree ≤ d)
    (S : Finset (I → ℝ))
    (hs : ∀ x ∈ S, x ∈ Metric.ball a (boxSize B (tolerance B)) ∧
      H.eval Q x = 0 ∧ Injective (fderiv ℝ (H.eval Q) x)) :
    S.card ≤ (d+2)^(cost B D * e B) := by
  let A := H.ambient hK d
  let Y := fromE (I ⊕ J) ⁻¹' (K ∩ H.transverse Q)
  have hY : SignBudget coords Y (charge B D d) := budget_mono
    (budget_E _ (budget_inter hK.2.1 (H.transverse_budget Q hd))) (by unfold charge; omega)
  have h := he _ _ B (charge B D d) H.bundle A Y H.dim_bound H.dim_fiber
    (fun i j => (H.bundle_degree i j).trans (by unfold charge; omega)) hY
    (H.transverse_rank Q) (fun _ hx => hx.1) (intoE J (H.val a))
  let f := intoE (I ⊕ J) ∘ H.emb
  have hi : Injective f := by
    intro u v hh
    have hh' : H.emb u = H.emb v := by simpa [f] using congrArg (fromE (I ⊕ J)) hh
    exact funext fun i => congrFun hh' (.inl i)
  have hm : MapsTo f (S : Set (I → ℝ)) (Y ∩ A.H ⁻¹' {intoE J (H.val a)}) := by
    intro x hx
    obtain ⟨hb,hq,hr⟩ := hs x hx
    have hF : fromE (I ⊕ J) (f x) = H.emb x := from_into _ _
    constructor
    · change fromE _ (f x) ∈ K ∩ H.transverse Q
      rw [hF]
      refine ⟨hK.2.2.2.2 hb, fun i => congrFun hq i, ?_⟩
      rwa [restriction_emb _ _ (Metric.ball_subset_ball (boxSize_le H.size _) hb)]
    · change intoE J (H.endpoint (tolerance B) (fromE _ (f x))) = _
      rw [hF, H.endpoint_emb _ hb]
  have hl := (encard_le_encard_of_injOn hm hi.injOn).trans h
  have hn : S.card ≤ (charge B D d + 2)^e B := by
    exact Nat.cast_le.mp ((show (S.card : ℕ∞) = (S : Set (I → ℝ)).encard by simp).le.trans hl)
  rw [pow_mul]
  exact hn.trans (Nat.pow_le_pow_left (charge_bound _ _ _) _)

end
end SharpLN.Ordinary.LocalGraph
