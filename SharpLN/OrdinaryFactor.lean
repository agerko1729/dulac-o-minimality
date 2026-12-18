module

public import SharpLN.OrdinaryEndpoint
public import SharpLN.OrdinaryHorizontal

@[expose] public section

/-!
# Factorization through the polynomial contact form

The horizontal derivative of the endpoint map vanishes wherever
all iterates of its commutator vanish. This computation uses
the ambient differential at every point of the flat locus.
-/

namespace SharpLN.Ordinary.LocalGraph

open MvPolynomial AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

def Flat (z : I ⊕ J → ℝ) : Prop :=
  ∀ j k, bracket (H.liftField j) (H.speed (boxSize B T)) k ∈
    flatIdeal (H.speed (boxSize B T)) (travel a (boxSize B T) z)

theorem emb_flat {x : I → ℝ} (hx : x ∈ Metric.ball a (margin B)) :
    H.Flat T (H.emb x) := by
  let s := boxSize B T
  let v := fun i => (a i - x i) / s
  have he : travel a s (H.emb x) = H.frozen v x := by
    funext k
    cases k <;> simp [frozen, v, emb]
  intro j k
  rw [he]
  exact H.frozen_flat _ v hx j k

theorem travel_horizontal (s : ℝ) (z : I ⊕ J → ℝ) (j : I) :
    travelD s (H.horizontal z j) =
      value (H.liftField j) (travel a s z) - value (vel s j) (travel a s z) := by
  have he : travel a s z ∘ Sum.inl = z := funext (travel_inl a s z)
  funext k
  rcases k with (i | k) | i
  · simp [travelD, horizontal, Pi.single_apply, value, liftField, vel, eq_comm]
  · simp [travelD, horizontal, value, liftField, vel, eval_rename, he]
  · by_cases h : j = i <;> simp [travelD, horizontal, value, liftField, vel, h, eq_comm]

theorem endpoint_kills {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) (hf : H.Flat T z) (j : I) :
    fderiv ℝ (H.endpoint T) z (H.horizontal z j) = 0 := by
  funext k
  rw [H.endpoint_deriv T hz, H.travel_horizontal]
  exact flow_kills (by linarith [Nat.cast_nonneg (α := ℝ) B]) (H.travel_bound T hz)
    (H.converges T (.inl (.inr k))) (H.vel_bracket (boxSize_pos H.size T).ne' j)
    (hf j) (by rw [PathPolynomial.diff_X]; rfl)

theorem endpoint_factor {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) (hf : H.Flat T z)
    (v : I ⊕ J → ℝ) :
    fderiv ℝ (H.endpoint T) z v = fderiv ℝ (H.endpoint T) z (vertical (H.contact z v)) := by
  conv_lhs => arg 2; rw [H.decompose z v]
  simp only [map_add, map_sum, map_smul, H.endpoint_kills T hz hf, smul_zero,
    Finset.sum_const_zero, zero_add]

theorem contact_error {z : I ⊕ J → ℝ} (hz : z ∈ box a B T) (hf : H.Flat T z)
    (v : I ⊕ J → ℝ) :
    ‖fderiv ℝ (H.endpoint T) z v - H.contact z v‖ ≤ 1 / (T+1 : ℝ) * ‖H.contact z v‖ := by
  rw [H.endpoint_factor T hz hf]
  exact H.endpoint_error T hz _

end
end SharpLN.Ordinary.LocalGraph
