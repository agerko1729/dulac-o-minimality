module

public import SharpLN.OrdinaryConstant
public import SharpLN.OrdinaryInvariant
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# A compact support for the contact identity

On the extended space, partition the zero locus of the
horizontal commutators by tangency to the speed field.
For each fixed velocity the graph lies in the closed
support of the tangent pieces. Substituting the return
velocity and intersecting with the box gives the required
compact set. This reduction uses no multiplicity estimate.
-/

namespace SharpLN.Ordinary.LocalGraph

open MvPolynomial Set Function AnnularRecursion

noncomputable section

set_option autoImplicit false

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a : I → ℝ} {B : ℕ} (H : LocalGraph I J a B) (T : ℕ)

def commutator (u : I × Extended I J) := bracket (H.liftField u.1) (H.speed (boxSize B T)) u.2

def locus := {z | ∀ u, MvPolynomial.eval z (H.commutator T u) = 0}

theorem commutator_degree (u : I × Extended I J) : (H.commutator T u).totalDegree ≤ 2*B+1 := by
  have h := PathPolynomial.diff_degree (H.liftField u.1) B (H.lift_degree u.1)
    (H.speed (boxSize B T) u.2)
  have h' := PathPolynomial.diff_degree (H.speed (boxSize B T)) (B+1) (H.speed_degree _) (H.liftField u.1 u.2)
  have := H.speed_degree (boxSize B T) u.2
  have := H.lift_degree u.1 u.2
  unfold commutator bracket
  exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem compact_box : IsCompact (box (J := J) a B T) := by
  let u := Sum.elim (fun j => a j - boxSize B T) (fun _ : J => -(B : ℝ))
  let v := Sum.elim (fun j => a j + boxSize B T) (fun _ : J => (B : ℝ))
  have he : box (J := J) a B T = Icc u v := by
    ext z
    change _ ↔ (∀ k, u k ≤ z k) ∧ (∀ k, z k ≤ v k)
    constructor
    · intro hz
      constructor
      · rintro (j | k)
        · exact sub_le_comm.mp ((abs_le.mp (hz.1 j)).2)
        · exact (abs_le.mp (hz.2 k)).1
      · rintro (j | k)
        · change z (.inl j) ≤ a j + boxSize B T
          linarith [(abs_le.mp (hz.1 j)).1]
        · exact (abs_le.mp (hz.2 k)).2
    · rintro ⟨hl,hr⟩
      refine ⟨fun j => ?_, fun k => abs_le.mpr ⟨hl (.inr k),hr (.inr k)⟩⟩
      have h₁ : a j - boxSize B T ≤ z (.inl j) := hl (.inl j)
      have h₂ : z (.inl j) ≤ a j + boxSize B T := hr (.inl j)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [he]
  exact isCompact_Icc

def speedSupport (C : TangentCover (H.speed (boxSize B T)) (H.locus T)) :=
  box a B T ∩ travel a (boxSize B T) ⁻¹' C.support

variable (C : TangentCover (H.speed (boxSize B T)) (H.locus T))

theorem compact_support : IsCompact (H.speedSupport T C) :=
  (compact_box T).inter_right (isClosed_closure.preimage (travel_smooth a _).continuous)

theorem support_flat {z : I ⊕ J → ℝ} (hz : z ∈ H.speedSupport T C) : H.Flat T z :=
  fun j k => C.flat (fun _ h => h (j,k)) hz.2

theorem emb_support {x : I → ℝ} (hx : x ∈ Metric.ball a (boxSize B T)) :
    H.emb x ∈ H.speedSupport T C := by
  let s := boxSize B T
  let v := fun i => (a i - x i) / s
  refine ⟨H.emb_box T (Metric.ball_subset_closedBall hx), ?_⟩
  have he : travel a s (H.emb x) = H.frozen v x := by
    funext k
    cases k <;> simp [frozen, v, emb]
  change travel a s (H.emb x) ∈ C.support
  rw [he]
  exact C.mapsTo Metric.isOpen_ball
    (fun _ h => (H.frozen_smooth v h).differentiableAt (by norm_num))
    (fun {y} h u => flat_eval (H.frozen_flat s v h u.1 u.2))
    (fun _ h => ⟨s • v, H.frozen_speed s v h⟩) (Metric.ball_subset_ball (boxSize_le H.size T) hx)

end
end SharpLN.Ordinary.LocalGraph
