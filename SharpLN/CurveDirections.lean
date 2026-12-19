module

public import SharpLN.RayGeneric

@[expose] public section

/-!
# A pair of normalized kernel directions

If no coordinate is injective on the kernel of the other rows,
choose one normalized vector, then a second vector vanishing
at the first pivot. Clear the second pivot of the first vector.
The two selected columns can then be recovered independently.
-/

namespace SharpLN.Annular.CurveRank

open Ray

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : V ι →L[ℂ] V ι) (i : ι)

def Regular : Prop := ∃ k, ∀ v, v k = 0 → (∀ j ≠ i, D v j = 0) → v = 0

omit [Fintype ι] [DecidableEq ι] in
private theorem normalized (h : ¬Regular D i) (j : ι) :
    ∃ k v, v j = 0 ∧ v k = 1 ∧ ∀ t ≠ i, D v t = 0 := by
  unfold Regular at h
  push Not at h
  obtain ⟨v, hv, hh, hn⟩ := h j
  have he : ∃ k, v k ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  obtain ⟨k, hk⟩ := he
  exact ⟨k, (v k)⁻¹ • v, by simp [hv], by simp [hk], fun t ht => by simp [hh t ht]⟩

omit [Fintype ι] in
theorem on_axis (y : V ι) (h : ∀ j ≠ i, y j = 0) : y = Pi.single i (y i) := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, h _ hj]

omit [Fintype ι] in
theorem directions (h : ¬Regular D i) :
    ∃ (j k : ι) (v w : V ι) (s t : ℂ), j ≠ k ∧
      v j = 1 ∧ v k = 0 ∧ D v = Pi.single i s ∧
      w k = 1 ∧ w j = 0 ∧ D w = Pi.single i t := by
  obtain ⟨j, v, _, hv, hd⟩ := normalized D i h i
  obtain ⟨k, w, hw, hw', he⟩ := normalized D i h j
  have hjk : j ≠ k := by rintro rfl; rw [hw] at hw'; exact zero_ne_one hw'
  let u := v - v k • w
  refine ⟨j, k, u, w, D u i, D w i, hjk, by simp [u, hv, hw], by simp [u, hw'],
    on_axis i _ ?_, hw', hw, on_axis i _ he⟩
  intro t ht
  simp [u, hd t ht, he t ht]

end
end SharpLN.Annular.CurveRank
