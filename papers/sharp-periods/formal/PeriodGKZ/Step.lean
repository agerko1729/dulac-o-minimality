module

public import PeriodGKZ.Frame

@[expose] public section

/-!
# Eliminating a moment with a nonzero differential relation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GKZ

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Flat Flat.Volume Volumes Set

namespace Frame

variable {m d l : ℕ} (F : Frame m d l) {M : Array m d l} (hM : F.relation M)
  {i j : J m d l} (hn : M i j ≠ 0)

def reduced : Sys m d l where
  den := M i j * F.system.den
  nonzero := mul_ne_zero hn F.system.nonzero
  num a := trim (F.active.erase j) (F.system.num a * restore M i j)

theorem subset : (F.reduced hn).regular ⊆ F.system.regular := by
  intro x hx
  change eval x (M i j * F.system.den) ≠ 0 at hx
  rw [map_mul] at hx
  exact right_ne_zero_of_mul hx

include hM

theorem project :
    (F.reduced hn).Solution (Flat.Volume.interior (F.reduced hn)) (cut (F.active.erase j) moments) ∧
      ∀ x ∈ Flat.Volume.interior (F.reduced hn),
        times (F.back * restore M i j) (cut (F.active.erase j) moments) x =
          scaled (F.reduced hn).den moments x := by
  let U := Flat.Volume.interior (F.reduced hn)
  have hu : U ⊆ F.domain := fun _ hx => ⟨F.subset hn hx.1,hx.2⟩
  let t := F.active.erase j
  have hr (x : Space m d l) (hx : x ∈ U) :
      (evalM x (restore M i j)).mulVec (cut t moments x) =
        eval x (M i j) • cut F.active moments x :=
    restore_mask _ _ _ _ _ _ (F.kills hM (hu hx))
  refine ⟨⟨inter_subset_left,?_,?_⟩,?_⟩
  · intro x hx
    rw [← cut_cut (erase_subset j F.active)]
    exact Stage.cut_diff F.solution t (hu hx)
  · intro x hx a
    change eval x (M i j * F.system.den) • dv a (cut t moments) x =
      (evalM x (trim t (F.system.num a * restore M i j))).mulVec (cut t moments x)
    rw [map_mul,mul_smul,trim_apply,map_mul,← Matrix.mulVec_mulVec,hr x hx,
      Matrix.mulVec_smul,← F.solution.ode x (hu hx) a,mask_scale,mask_scale,
      ← dv_cut,cut_cut (Finset.erase_subset _ _)]
  · intro x hx
    change (evalM x (F.back * restore M i j)).mulVec (cut t moments x) =
      eval x (M i j * F.system.den) • moments x
    rw [map_mul,map_mul,← Matrix.mulVec_mulVec,hr x hx,Matrix.mulVec_smul,mul_smul]
    exact congrArg (eval x (M i j) • ·) (F.recovery x (hu hx))

def step : Frame m d l where
  system := F.reduced hn
  active := F.active.erase j
  back := F.back * restore M i j
  valid x hx := F.valid x (F.subset hn hx)
  coeff a := (restore_supported M i j (F.support hM) (F.coeff a)).trim _
  solution := (F.project hM hn).1
  recovery := (F.project hM hn).2

theorem step_card : (F.step hM hn).active.card+1 = F.active.card := by
  apply card_erase_add_one
  by_contra hj
  exact hn (F.support hM _ _ hj)

end Frame

end SharpPeriods.GKZ
