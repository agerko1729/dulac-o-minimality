module

public import SharpLN.TrackDepth

/-!
# Tests for the side occupied by an inverse branch

Over a generic target all cuts and parameters outside
the active equations are strict. At an ordinary face
there is at most one remaining test.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Arrangement.Model

open Set Filter Function
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [Fintype I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {age : I → ℕ}
  {g : X → E} {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} {H : I → X → ℝ}
  {a : Arrangement g age H d l} {w : Track age H} {y : E} (c : a.Model w y)

theorem stable : ∀ᶠ z in 𝓝 y, (∀ i, 0 < w.t i → 0 < c.sol.inv z i) ∧
    ∀ i, age i ≤ w.size → H i w.x ≠ 0 → 0 < w.word.signed H i (c.base z) := by
  have hi (i) : ∀ᶠ z in 𝓝 y, 0 < w.t i → 0 < c.sol.inv z i := by
    by_cases ht : 0 < w.t i
    · have hc := (continuous_apply i).continuousAt.comp c.sol.smooth.continuousAt
      exact (hc.tendsto.eventually (lt_mem_nhds (by simpa [c.sol.eq] using ht))).mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have hj (i) : ∀ᶠ z in 𝓝 y, age i ≤ w.size → H i w.x ≠ 0 → 0 < w.word.signed H i (c.base z) := by
    by_cases hi : age i ≤ w.size ∧ H i w.x ≠ 0
    · have hpos : 0 < w.word.signed H i w.x :=
        lt_of_le_of_ne (w.mem.2 _ hi.1) (fun h => hi.2 ((w.word.signed_zero H _ _).mp h.symm))
      exact (((a.signed_cont w.word (w.word.to_root H w.mem) i).tendsto.comp c.drift).eventually
        (lt_mem_nhds hpos)).mono (fun _ h _ _ => h)
    · exact Eventually.of_forall fun _ h h' => (hi ⟨h,h'⟩).elim
  exact (eventually_all.mpr hi).and (eventually_all.mpr hj)

theorem strict : ∀ᶠ z in 𝓝[(a.exceptions 1)ᶜ] y, z ∈ c.branch.side →
    (∀ i, 0 < c.sol.inv z i) ∧
      ∀ i, age i ≤ w.size → i ∉ w.word.active w.size → 0 < w.word.signed H i (c.base z) := by
  filter_upwards [self_mem_nhdsWithin,c.correct.filter_mono nhdsWithin_le_nhds] with z hz he hh
  obtain ⟨ht,hi⟩ := (c.allowed z).mp hh
  have hx : c.base z ∈ w.word.closed H := by
    refine ⟨he.1,fun i hj => ?_⟩
    by_cases ha : i ∈ w.word.active w.size
    · exact ((w.word.signed_zero H _ _).mpr ((w.word.cuts_zero H _).mp he.1 i ha)).ge
    · exact hi i hj ha
  let p := Track.make w.word (c.base z) (c.sol.inv z) hx ht
  have hd : ¬ 1 ≤ p.depth := fun h => hz ⟨p,h,he.2⟩
  obtain ⟨hf,hr⟩ := p.depth_zero (by omega)
  refine ⟨hr,fun i h₁ h₂ => lt_of_le_of_ne (hi i h₁ h₂) (fun h => ?_)⟩
  exact (hf.2 i h₁ h₂) ((w.word.signed_zero H _ _).mp h.symm)

theorem interior (hm : w.middle) : ∀ᶠ z in 𝓝 y, z ∈ c.branch.side := by
  filter_upwards [c.stable] with z h
  exact (c.allowed z).mpr ⟨fun i => (h.1 i (hm.2 i)).le,fun i hi ha => (h.2 i hi (hm.1.2 i hi ha)).le⟩

theorem terminal {i : Fin w.size} (h : w.endpoint i) :
    ∀ᶠ z in 𝓝[(a.exceptions 1)ᶜ] y, c.sol.height i z ≠ 0 ∧ (z ∈ c.branch.side ↔ 0 < c.sol.height i z) := by
  filter_upwards [c.stable.filter_mono nhdsWithin_le_nhds,c.strict] with z hh ht
  have hm (hp : 0 ≤ c.sol.height i z) : z ∈ c.branch.side := by
    refine (c.allowed z).mpr ⟨?_,fun j hj ha => (hh.2 j hj (h.1.2 j hj ha)).le⟩
    intro k
    by_cases hk : k = i
    · subst k; exact hp
    · exact (hh.1 k (h.2.2 k hk)).le
  exact ⟨fun he => (show 0 < c.sol.height i z from (ht (hm he.ge)).1 i).ne' he,
    fun h => (ht h).1 i,fun hp => hm hp.le⟩

theorem crease {i : I} (hd : w.depth ≤ 1) (hi : w.extra i) :
    ∀ᶠ z in 𝓝[(a.exceptions 1)ᶜ] y, z ∈ c.branch.side ↔ 0 < w.word.signed H i (c.base z) := by
  obtain ⟨hc,hu⟩ := w.cut_zero hd hi
  filter_upwards [c.stable.filter_mono nhdsWithin_le_nhds,c.strict] with z hh ht
  refine ⟨fun h => (ht h).2 i hi.1 hi.2.1,fun h => (c.allowed z).mpr ?_⟩
  refine ⟨fun j => (hh.1 j (hc j)).le,fun j hj ha => ?_⟩
  by_cases he : H j w.x = 0
  · rw [hu j ha he]; exact h.le
  · exact (hh.2 j hj he).le

end

end SharpLN.FiberDescent.Degree.Arrangement.Model
