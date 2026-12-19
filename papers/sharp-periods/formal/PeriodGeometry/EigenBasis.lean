module

public import PeriodGeometry.Flow

@[expose] public section

/-!
# The first vector of a simultaneous triangular basis

Commuting complex endomorphisms have a common eigenvector.
An invertible rank-one modification of the identity can put
that vector in the first column.
-/

set_option autoImplicit false

noncomputable section

open Matrix Module

namespace SharpPeriods.Exponential

variable {r s : ℕ}

private theorem common {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (S : Finset (Fin s)) (M : Fin s → End ℂ V) (hc : ∀ i j, Commute (M i) (M j)) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ S, ∃ a : ℂ, M i v = a • v := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, by simp⟩
  | insert i S hi ih =>
    obtain ⟨a,ha⟩ := (M i).exists_eigenvalue
    let W := (M i).eigenspace a
    have : Nontrivial W := W.nontrivial_iff_ne_bot.mpr ha
    have hj (j) : ∀ v ∈ W, M j v ∈ W := by
      intro v hv
      apply End.mem_eigenspace_iff.mpr
      have he : M i (M j v) = M j (M i v) := DFunLike.congr_fun (hc i j).eq v
      rw [he, End.mem_eigenspace_iff.mp hv, map_smul]
    let F (j) : End ℂ W := (M j).restrict (hj j)
    have hF (j k) : Commute (F j) (F k) := by
      apply LinearMap.ext
      intro v
      exact Subtype.ext (DFunLike.congr_fun (hc j k).eq (v : V))
    obtain ⟨v,hv,he⟩ := ih F hF
    refine ⟨v,fun h => hv (Subtype.ext h),fun j h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨a,End.mem_eigenspace_iff.mp v.property⟩
    · obtain ⟨b,hb⟩ := he j h
      exact ⟨b,congrArg Subtype.val hb⟩

theorem common_vector (M : Fin s → Mat (r+1)) (hc : Commuting M) :
    ∃ v : Fin (r+1) → ℂ, v ≠ 0 ∧ ∀ i, ∃ a : ℂ, M i *ᵥ v = a • v := by
  have h (i j) : Commute (endo (M i)) (endo (M j)) := (hc i j).map Matrix.toLinAlgEquiv'
  obtain ⟨v,hv,he⟩ := common Finset.univ (fun i => endo (M i)) h
  exact ⟨v,hv,fun i => he i (Finset.mem_univ _)⟩

private theorem functional (v : Fin (r+1) → ℂ) (hv : v ≠ 0) :
    ∃ f : (Fin (r+1) → ℂ) →ₗ[ℂ] ℂ, f (Pi.single 0 1) = 1 ∧ f v ≠ 0 := by
  let p (i : Fin (r+1)) : (Fin (r+1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  by_cases h : v 0 = 0
  · have he : ∃ j, v j ≠ 0 := by
      by_contra! he
      exact hv (funext he)
    obtain ⟨j,hj⟩ := he
    have h0 : j ≠ 0 := fun e => hj (e ▸ h)
    exact ⟨p 0 + p j, by simp [p,h0], by simpa [p,h] using hj⟩
  · exact ⟨p 0, by simp [p], h⟩

theorem change_first (v : Fin (r+1) → ℂ) (hv : v ≠ 0) :
    ∃ U : (Mat (r+1))ˣ, (U : Mat (r+1)) *ᵥ Pi.single 0 1 = v := by
  obtain ⟨f,hf,hv'⟩ := functional v hv
  let e : Fin (r+1) → ℂ := Pi.single 0 1
  let F : End ℂ (Fin (r+1) → ℂ) := LinearMap.id + f.smulRight (v-e)
  have he : F e = v := by
    change e + f e • (v-e) = v
    rw [hf, one_smul]
    abel
  have h (x) : f (F x) = f x * f v := by
    change f (x + f x • (v-e)) = _
    rw [map_add,map_smul,map_sub,hf,smul_eq_mul]
    ring
  have hi : Function.Injective F := by
    intro x y hxy
    have hh := congrArg f hxy
    rw [h,h] at hh
    change x + f x • (v-e) = y + f y • (v-e) at hxy
    rw [mul_right_cancel₀ hv' hh] at hxy
    exact add_right_cancel hxy
  let A : Mat (r+1) := toLinAlgEquiv'.symm F
  have hA (x) : A *ᵥ x = F x := DFunLike.congr_fun (toLinAlgEquiv'.apply_symm_apply F) x
  obtain ⟨U,hU⟩ := (Matrix.mulVec_injective_iff_isUnit (A := A)).mp
    (fun x y he => hi ((hA x).symm.trans (he.trans (hA y))))
  exact ⟨U, by rw [hU,hA]; exact he⟩

end SharpPeriods.Exponential
