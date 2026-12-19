module

public import PeriodStokes.Derivative
public import PeriodStokes.Close
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PeriodCycles.Simplex

@[expose] public section

/-!
# Regularizing each coordinate in the Euclidean norm
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

namespace Regularize

variable {n m : ℕ} {g : RealSpace n → RealSpace m}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev coords (n : ℕ) : Space n ≃L[ℝ] RealSpace n := EuclideanSpace.equiv (Fin n) ℝ

abbrev lift (n : ℕ) : RealSpace n ≃L[ℝ] Space n := (coords n).symm

def body (h : ContinuousOn g (simplex n)) (i : Fin m) : Body (Space n) where
  S := coords n ⁻¹' simplex n
  compact := ((coords n).toHomeomorph.isCompact_preimage).mpr (compact_simplex n)
  convex := (convex_simplex n).linear_preimage (coords n).toLinearEquiv.toLinearMap
  nonempty := ⟨0,by simp [simplex]⟩
  g := ⟨fun x => g (coords n x.val) i, (continuous_apply i).comp
    (h.comp_continuous ((coords n).continuous.comp continuous_subtype_val) (fun x => x.property))⟩

variable (h : ContinuousOn g (simplex n)) (t : ℝ)

def map (x : RealSpace n) (i : Fin m) := (body h i).value t (lift n x)

def partialMap (i : Fin m) (x : RealSpace n) :=
  ((body h i).linear t (lift n x)).comp (lift n).toContinuousLinearMap

def linear (x : RealSpace n) := ContinuousLinearMap.pi (fun i => partialMap h t i x)

theorem derivative (ht : 0 < t) (x : RealSpace n) : HasFDerivAt (map h t) (linear h t x) x :=
  hasFDerivAt_pi.mpr (fun i => ((body h i).derivative t (lift n x) ht).comp x (lift n).hasFDerivAt)

theorem partial_lipschitz (ht : 0 < t) (i : Fin m) : ∃ K, LipschitzWith K (partialMap h t i) := by
  obtain ⟨K,hK⟩ := (body h i).linear_lipschitz t ht
  let L := (ContinuousLinearMap.compL ℝ (RealSpace n) (Space n) ℝ).flip (lift n).toContinuousLinearMap
  exact ⟨_,L.lipschitzWith.comp (hK.comp (lift n).toContinuousLinearMap.lipschitzWith)⟩

theorem linear_lipschitz (ht : 0 < t) : ∃ K, LipschitzWith K (linear h t) := by
  choose C hC using partial_lipschitz h t ht
  let K := ∑ i, C i
  have hf (i : Fin m) : LipschitzWith K (partialMap h t i) :=
    (hC i).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _))
  refine ⟨K,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hp := (hf i).dist_le_mul x y
  rw [dist_eq_norm] at hp
  exact ((partialMap h t i x - partialMap h t i y).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

theorem close {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ simplex n, ‖map h t x - g x‖ ≤ ε := by
  have hv := eventually_all.mpr (fun i => (body h i).close ε he)
  filter_upwards [hv] with t ht
  intro x hx
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro i
  exact ht i ⟨lift n x,hx⟩

end Regularize

end SharpPeriods.Stokes
