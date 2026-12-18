module

public import SharpLN.TrackJoin
public import SharpLN.ModelSides
public import SharpLN.LastSide

/-!
# Cancellation between a parent and child cone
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

theorem depth_le (hy : y ∉ a.exceptions 2) (he : a.imagePoint w = y) : w.depth ≤ 1 :=
  Nat.lt_succ_iff.mp (lt_of_not_ge (fun h => hy ⟨w,h,he⟩))

theorem match_edge (hy : y ∉ a.exceptions 2) (v : Word age (n+1)) (x : X) (t : Params n)
    (hx : x ∈ v.closed H) (ht : 0 ≤ t)
    (c : a.Model (Track.lower v x t hx ht) y) (e : a.Model (Track.upper v x t hx ht) y) :
    Matched (a.exceptions 1)ᶜ y c.branch.side e.branch.side
      (a.mark (Track.lower v x t hx ht)) (a.mark (Track.upper v x t hx ht)) := by
  let u := v.parent
  have hu := v.take_closed H (Nat.le_succ n) hx
  let A := a.localCuts u x hu
  let B := a.localCuts v x hx
  let V := u.rays d
  let W := v.rays d
  let p : Solution A V y t := c.sol
  let q : Solution B W y (Fin.snoc t 0) := e.sol
  have hh : y - V t = g x := c.center
  have hs : ∀ᶠ z in 𝓝[(a.exceptions 1)ᶜ] y, z ∈ c.branch.side ↔ 0 < p.cut B z := by
    have h := c.crease (a.depth_le hy c.eq) (Track.lower_extra v x t hx ht)
    filter_upwards [h] with z hz
    change z ∈ c.branch.side ↔ 0 < v.cuts H (c.base z) (Fin.last n)
    rw [Word.child_last]
    exact hz
  have hzero : (Track.upper v x t hx ht).t (Fin.last n) = 0 := Fin.snoc_last (α := fun _ => ℝ) 0 t
  have hr := e.terminal ((Track.upper v x t hx ht).ray_zero (a.depth_le hy e.eq) hzero).1
  change Matched _ _ _ _ (weight (fderiv ℝ A (g x)) V) (weight (fderiv ℝ B (g x)) W)
  rw [← hh]
  exact p.match_last q (v.parent_rays d)
    (Eventually.of_forall (fun z => Word.child_prefix H _ v)) hs hr
    (by rw [hh]; exact (a.cuts_smooth u hu).differentiableAt one_ne_zero)
    (by rw [hh]; exact a.cuts_smooth v hx)
    (by rw [hh]; exact a.transverse _ _ _ _ hu)
    (by rw [hh]; exact a.transverse _ _ _ _ hx)

theorem match_join (hy : y ∉ a.exceptions 2) (h : Track.Join w z)
    (c : a.Model w y) (e : a.Model z y) :
    Matched (a.exceptions 1)ᶜ y c.branch.side e.branch.side (a.mark w) (a.mark z) := by
  cases h with
  | mk v x t hx ht => exact a.match_edge hy v x t hx ht c e

end

end SharpLN.FiberDescent.Degree.Arrangement
