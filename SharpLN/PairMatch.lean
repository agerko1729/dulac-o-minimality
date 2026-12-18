module

public import SharpLN.JoinMatch
public import SharpLN.TrackPair
public import SharpLN.SwitchSign

/-!
# The signed degree vanishes on a dense set

At ordinary boundary points we compute the side from
the transverse derivative. The corresponding integer
weights match by the two cut determinant formulas.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.FiberDescent.Degree.Arrangement

open Set Function Filter
open scoped Topology

noncomputable section

variable {I X E : Type*} [DecidableEq I] [Fintype I] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {age : I → ℕ} {n : ℕ} {H : I → X → ℝ} {g : X → E}
  {d : Finset I → Finset I → E} {l : E →L[ℝ] ℝ} (a : Arrangement g age H d l)
  {w z : Track age H} {y : E}

theorem match_turn (hy : y ∉ a.exceptions 2) (h : Track.Turn w z)
    (c : a.Model w y) (e : a.Model z y) :
    Matched (a.exceptions 1)ᶜ y c.branch.side e.branch.side (a.mark w) (a.mark z) := by
  obtain ⟨i,j,h,hi,rfl⟩ := h
  let z := w.turn i j h
  have hz : z.t i = 0 := hi
  let V := w.word.rays d
  let W := (w.word.switch i j h).rays d
  let A := a.localCuts w.word w.x w.mem
  let B := a.localCuts (w.word.switch i j h) w.x z.mem
  let p : Solution A V y w.t := c.sol
  let q : Solution B W y w.t := e.sol
  have he : y - V w.t = g w.x := c.center
  have he' : y - W w.t = g w.x := e.center
  have hd : DifferentiableAt ℝ A (g w.x) := (a.cuts_smooth _ w.mem).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ B (g w.x) := (a.cuts_smooth _ z.mem).differentiableAt one_ne_zero
  have hr (k : Fin w.size) (hk : k ≠ i) : W (axis k) = V (axis k) := by
    change (w.word.switch i j h).rays d (axis k) = w.word.rays d (axis k)
    rw [Word.rays_axis,Word.rays_axis,w.word.switch_ray d i j h k hk]
  have ha : ∀ᶠ v in 𝓝 (y-V w.t), A v = 0 → B v = 0 :=
    Eventually.of_forall (fun _ hh => (w.word.switch_zero H i j h _).mpr hh)
  have hs := c.terminal (w.ray_zero (a.depth_le hy c.eq) hi).1
  have ht := e.terminal (z.ray_zero (a.depth_le hy e.eq) hz).1
  have hm := p.match_ray q hi hr ha hs (ht.mono (fun _ h => h.2))
    (by rw [he]; exact hd) (by rw [he']; exact hd')
    (by rw [he]; exact a.transverse _ _ _ _ w.mem)
    (by rw [he']; exact a.transverse _ _ _ _ z.mem) (by
      rw [he,he']
      exact w.word.switch_sign H (a.chart w.x (w.word.to_root H w.mem)).inv i j h V hd hd')
  rw [he,he'] at hm
  exact hm

theorem matched_pair (hy : y ∉ a.exceptions 2) (h : Track.Pair w z)
    (c : a.Model w y) (e : a.Model z y) :
    Matched (a.exceptions 1)ᶜ y c.branch.side e.branch.side (a.mark w) (a.mark z) := by
  cases h with
  | inside h => exact .full (((c.interior h).and (e.interior h)).filter_mono nhdsWithin_le_nhds)
  | up h => exact a.match_join hy h c e
  | down h => exact (a.match_join hy h e c).symm
  | side h => exact a.match_turn hy h c e

theorem pairs [FiniteDimensional ℝ E] (y : E) (hy : y ∉ a.exceptions 2) :
    Nonempty (Pairing a.imagePoint a.mark (a.exceptions 1)ᶜ y) := by
  let c := fun w : a.imagePoint ⁻¹' {y} => (a.makeModel _ w.prop).some
  obtain ⟨p,hp⟩ := Track.regular_mates a hy
  exact ⟨⟨fun w => (c w).branch,fun w _ => a.mark_near w,p,fun w => a.matched_pair hy (hp w) _ _⟩⟩

theorem regular_dense [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ E]
    (hk : 2 ≤ Module.finrank ℝ E) (v : E) (hv : l v = 1) :
    Dense {y | y ∉ a.exceptions 1 ∧ (a.imagePoint ⁻¹' {y}).Finite ∧ count a.imagePoint a.mark y = 0} := by
  obtain ⟨b,hb⟩ := a.lower_image
  apply zero_dense a.proper _ _ _ a.pairs hv hb
  · exact (a.exceptions_bound 1 (by omega)).trans_lt (Nat.cast_lt.mpr (by omega))
  · exact (a.exceptions_bound 2 (by omega)).trans_lt (Nat.cast_lt.mpr (by omega))
  · exact image_mono (fun w h => (by decide : 1 ≤ 2).trans h)

end

end SharpLN.FiberDescent.Degree.Arrangement
