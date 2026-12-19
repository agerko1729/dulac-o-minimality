module

public import PeriodFlat.Stage
public import PeriodFlat.Restore

@[expose] public section

/-!
# The elimination step

One polynomial constraint gives a smaller state system.
The common denominator is multiplied by the chosen entry
and all matrix degrees increase by at most a factor of four.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Flat

open scoped BigOperators

open SharpPeriods.Connection Finset MvPolynomial Set

variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]


namespace Stage

variable {D₀ : Data n ι} (E : Stage D₀) {M : Mat n ι} (hM : E.constraint M)
    {i j : ι} (hij : M i j ≠ 0)

def smaller : Data n ι where
  den := M i j * E.system.den
  nonzero := mul_ne_zero hij E.system.nonzero
  num a := trim (E.active.erase j) (E.system.num a * restore M i j)

theorem new_domain : (E.smaller hij).regular ⊆ E.system.regular := by
  intro x hx
  change eval x (M i j * E.system.den) ≠ 0 at hx
  rw [map_mul] at hx
  exact right_ne_zero_of_mul hx

theorem cut_diff {U : Set (Point n)} {v : Point n → ι → ℝ} (hv : D₀.Solution U v)
    (s : Finset ι) {x : Point n} (hx : x ∈ U) : Diff (cut s v) x := by
  intro k
  by_cases hk : k ∈ s
  · simpa only [cut, mask, hk, ite_true] using hv.diff _ hx k
  · simp [cut, mask, hk]

include hM

theorem project {U : Set (Point n)} {v : Point n → ι → ℝ} (hU : IsOpen U)
    (hu : U ⊆ (E.smaller hij).regular) (hv : D₀.Solution U v) :
    (E.smaller hij).Solution U (cut (E.active.erase j) v) ∧
    ∀ x ∈ U, times (E.back * restore M i j) (cut (E.active.erase j) v) x =
      scaled (E.smaller hij).den v x := by
  have hu' := hu.trans (E.new_domain hij)
  obtain ⟨hs, he⟩ := E.transport hU hu' hv
  let t := E.active.erase j
  have hr (x : Point n) (hx : x ∈ U) :
      (evalM x (restore M i j)).mulVec (cut t v x) = eval x (M i j) • cut E.active v x :=
    restore_mask _ _ _ _ _ _ (E.constraint_kills hU hu' hv hM hx)
  refine ⟨⟨hu, fun x hx => cut_diff hv _ hx, ?_⟩, ?_⟩
  · intro x hx a
    change eval x (M i j * E.system.den) • dv a (cut t v) x =
      (evalM x (trim t (E.system.num a * restore M i j))).mulVec (cut t v x)
    rw [map_mul, mul_smul, trim_apply, map_mul, ← Matrix.mulVec_mulVec, hr x hx,
      Matrix.mulVec_smul, ← hs.ode x hx a, mask_scale, mask_scale,
      ← dv_cut, cut_cut (Finset.erase_subset _ _)]
  · intro x hx
    change (evalM x (E.back * restore M i j)).mulVec (cut t v x) =
      eval x (M i j * E.system.den) • v x
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hr x hx, Matrix.mulVec_smul, mul_smul]
    exact congrArg (eval x (M i j) • ·) (he x hx)

def step : Stage D₀ where
  system := E.smaller hij
  back := E.back * restore M i j
  active := E.active.erase j
  valid := (E.new_domain hij).trans E.valid
  coeff a := (restore_supported M i j (E.constraint_support hM) (E.coeff a)).trim _
  dead a b hb k := by simp only [smaller, trim, Matrix.of_apply, ite_eq_right hb]
  cols := restore_supported M i j (E.constraint_support hM) E.cols
  rows := by
    intro b hb k
    obtain ⟨hn, hs⟩ := Finset.mem_erase.mp hb
    rw [restore_product, E.rows b hs k, E.rows b hs j, ite_eq_right hn, zero_mul, sub_zero]
    simp only [smaller, ite_mul, zero_mul, mul_comm E.system.den]
  transport := E.project hM hij

theorem step_card : (E.step hM hij).active.card + 1 = E.active.card := by
  apply card_erase_add_one
  by_contra hj
  exact hij (E.constraint_support hM _ _ hj)

theorem step_bound {a : ℕ} (hb : E.bounded a) : (E.step hM hij).bounded (4*a) := by
  obtain ⟨h₀, hD, hB⟩ := hb
  have hm := E.constraint_degree ⟨h₀, hD, hB⟩ hM
  have hh : Small (restore M i j) (3*a) := Small.restore M i j hm
  have ha : a ≤ 4*a := by omega
  refine ⟨⟨h₀.1.trans ha, fun k => (h₀.2 k).mono ha⟩, ⟨?_, ?_⟩, (hB.mul hh).mono (by omega)⟩
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hm i j) hD.1).trans (by omega))
  · exact fun k => (((hD.2 k).mul hh).mono (show a+3*a ≤ 4*a by omega)).trim _

end Stage

end SharpPeriods.Flat
