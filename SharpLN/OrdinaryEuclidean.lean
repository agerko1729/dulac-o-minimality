module

public import SharpLN.OrdinarySigns

@[expose] public section

/-!
# Numbering the real coordinates

The ordinary box estimates use the sup norm. The fiber lemma
uses the Euclidean norm. A factor bounded by the fiber
dimension suffices in passing from one to the other.
-/

namespace SharpLN.Ordinary

open FiberDescent Set MvPolynomial

noncomputable section

set_option autoImplicit false

variable (σ : Type) [Fintype σ]

abbrev SpaceE := E (Fintype.card σ)

def fromE : SpaceE σ →L[ℝ] (σ → ℝ) :=
  ContinuousLinearMap.pi (fun i => EuclideanSpace.proj (Fintype.equivFin σ i))

def intoE : (σ → ℝ) →L[ℝ] SpaceE σ :=
  (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ((Fintype.equivFin σ).symm i))

@[simp] theorem fromE_apply (x : SpaceE σ) (i : σ) :
    fromE σ x i = x (Fintype.equivFin σ i) := rfl

@[simp] theorem intoE_apply (x : σ → ℝ) (i : Fin (Fintype.card σ)) :
    intoE σ x i = x ((Fintype.equivFin σ).symm i) := rfl

@[simp] theorem from_into (x : σ → ℝ) : fromE σ (intoE σ x) = x := by ext; simp

@[simp] theorem into_from (x : SpaceE σ) : intoE σ (fromE σ x) = x := by ext; simp

theorem fromE_bound (x : SpaceE σ) : ‖fromE σ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le x (Fintype.equivFin σ i)

theorem intoE_bound (x : σ → ℝ) : ‖intoE σ x‖ ≤ Fintype.card σ * ‖x‖ := by
  let u (i : Fin (Fintype.card σ)) := EuclideanSpace.single i (intoE σ x i)
  have he : intoE σ x = ∑ i, u i := by
    ext j
    simp [u]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Fintype.card σ), ‖x‖ := Finset.sum_le_sum fun i _ => by
      unfold u
      rw [PiLp.norm_single]
      exact norm_le_pi_norm x ((Fintype.equivFin σ).symm i)
    _ = _ := by simp

theorem compact_E {K : Set (σ → ℝ)} (h : IsCompact K) : IsCompact (fromE σ ⁻¹' K) := by
  have he : fromE σ ⁻¹' K = intoE σ '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨fromE σ x,hx,into_from σ x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [he]
  exact h.image (intoE σ).continuous

theorem budget_E {K : Set (σ → ℝ)} {D : ℕ} (h : SignBudget id K D) :
    SignBudget coords (fromE σ ⁻¹' K) D :=
  budget_affine h (fun i => X (Fintype.equivFin σ i)) (by simp) (fun _ _ => eval_X _)

end
end SharpLN.Ordinary
