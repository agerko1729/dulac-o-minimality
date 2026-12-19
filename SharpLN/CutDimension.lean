module

public import SharpLN.ConeImplicit
public import SharpLN.DegreeLines

/-!
# Dimension of regular levels on local patches

Completing the linearized equations gives a smooth
surjection from a neighborhood in the kernel onto
the level near each regular point.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree

open Module Filter Function Set
open scoped Topology

noncomputable section

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {A : E → T} {x : E}

theorem level_dimension (hd : ContDiffAt ℝ 1 A x) (hz : A x = 0)
    (hs : Surjective (fderiv ℝ A x)) :
    ∃ U ∈ 𝓝 x, dimH (U ∩ A ⁻¹' {0}) ≤ (finrank ℝ E - finrank ℝ T : ℕ) := by
  let L := fderiv ℝ A x
  have he : L.range = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨r,hr⟩ := L.toLinearMap.exists_rightInverse_of_surjective he
  let V := LinearMap.toContinuousLinearMap r
  have hV (a : T) : L (V a) = a := DFunLike.congr_fun hr a
  obtain ⟨c⟩ := solve (y := x) (V := V) (t := 0) (A := A)
    (by simpa using hd) (by simpa using hz) (by
      rw [map_zero,sub_zero]
      intro u v h
      exact (hV u).symm.trans (h.trans (hV v)))
  let p := fun y => y - V (L (y-x))
  let q := fun y => -L (y-x)
  have hp : Continuous p := continuous_id.sub (V.continuous.comp (L.continuous.comp (continuous_id.sub continuous_const)))
  have hq : Continuous q := (L.continuous.comp (continuous_id.sub continuous_const)).neg
  have ht : Tendsto (fun y => (p y,q y)) (𝓝 x) (𝓝 (x,0)) := by
    simpa [p,q] using (hp.prodMk hq).tendsto x
  let a := fun z : L.ker => x + z.val
  have ha : Differentiable ℝ a := (differentiable_const _).add L.ker.subtypeL.differentiable
  let D := {z | DifferentiableAt ℝ c.foot (a z)}
  have hD : DifferentiableOn ℝ (c.foot ∘ a) D := fun z hz => (hz.comp z (ha z)).differentiableWithinAt
  have hcov : ∀ᶠ y in 𝓝 x, A y = 0 → y ∈ (c.foot ∘ a) '' D := by
    have hpt : Tendsto p (𝓝 x) (𝓝 x) := by simpa [p] using hp.tendsto x
    filter_upwards [ht.eventually c.left,hpt.eventually (c.foot_smooth.eventually (by simp))] with y hy hu hz
    have he : p y - V (q y) = y := by simp only [p,q,map_neg,sub_neg_eq_add,sub_add_cancel]
    have hg : c.inv (p y) = q y := hy (he.symm ▸ hz)
    have hy : p y - x ∈ L.ker := by
      change L (p y - x) = 0
      simp [p,map_sub,hV]
    let z : L.ker := ⟨p y-x,hy⟩
    have he' : a z = p y := by simp [a,z]
    refine ⟨z,?_,?_⟩
    · change DifferentiableAt ℝ c.foot (a z)
      rw [he']; exact hu.differentiableAt one_ne_zero
    · rw [comp_apply,he',Solution.foot,hg,he]
  refine ⟨_,hcov,?_⟩
  have ht := L.toLinearMap.finrank_range_add_finrank_ker
  rw [he,finrank_top] at ht
  calc
    _ ≤ dimH ((c.foot ∘ a) '' D) := dimH_mono (fun _ h => h.1 h.2)
    _ ≤ dimH D := hD.dimH_image_le
    _ ≤ dimH (univ : Set L.ker) := dimH_mono (subset_univ _)
    _ = finrank ℝ L.ker := Real.dimH_univ_eq_finrank _
    _ ≤ _ := Nat.cast_le.mpr (by omega)

theorem image_dimension {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MetricSpace F] (f : X → F) (S : Set X) (n : ℕ)
    (h : ∀ x ∈ S, ∃ V ∈ 𝓝[S] x, dimH (f '' V) ≤ n) : dimH (f '' S) ≤ n := by
  apply (HereditarilyLindelofSpace.isLindelof S).induction_on (p := fun T => dimH (f '' T) ≤ n)
  · exact fun _ _ h hh => (dimH_mono (image_mono h)).trans hh
  · intro U hU hh
    rw [image_sUnion, dimH_sUnion (hU.image _)]
    exact iSup₂_le fun T ⟨s, hs, he⟩ => he ▸ hh s hs
  · exact h

end

end SharpLN.FiberDescent.Degree
