module

public import PeriodForms.Charts

@[expose] public section

/-!
# Gluing relative forms on a semialgebraic fiber

The weight of a chart vanishes on its polar locus.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Filter

open scoped Topology

namespace Charts

variable {n m : ℕ} (A : Charts m n m) {S : Set (RealSpace m)}

def Compatible (S : Set (RealSpace m)) : Prop :=
  ∀ i j, Same (S ∩ A.patch i ∩ A.patch j) (A.localForm i) (A.localForm j)

theorem weighted (i : Fin A.count) (x : RealSpace m) :
    A.den i x • A.num i x = (A.den i x)^2 • A.localForm i x := by
  by_cases h : A.den i x = 0
  · simp [h]
  · rw [localForm,smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ h,mul_one]

theorem agrees (h : A.Smooth) (hg : A.Compatible S) (i : Fin A.count) :
    Same (S ∩ A.patch i) A.blended (A.localForm i) := by
  intro k g x hx hy
  have hi := hy.self_of_nhds.2
  apply ContinuousAlternatingMap.ext
  intro v
  let w := (fderiv ℝ g x) ∘ v
  have hh (j : Fin A.count) :
      (A.den j (g x) • A.num j (g x)) w = (A.den j (g x))^2 • A.localForm i (g x) w := by
    by_cases hj : g x ∈ A.patch j
    · have hj' := hx.continuousAt.eventually ((A.open_patch h j).mem_nhds hj)
      have he := hg i j k g x hx (hy.and hj')
      have hv : A.localForm i (g x) w = A.localForm j (g x) w :=
        congrArg (fun a : Form n k ℂ => a v) he
      rw [A.weighted,hv]
      rfl
    · have hz : A.den j (g x) = 0 := not_ne_iff.mp hj
      simp [hz]
  change A.blended (g x) w = A.localForm i (g x) w
  rw [blended,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply]
  simp_rw [hh]
  rw [← Finset.sum_smul,← sq,inv_smul_smul₀ (A.sq_pos hi).ne']

theorem agrees_deriv (h : A.Smooth) (hg : A.Compatible S) (hc : A.Covers S)
    (i : Fin A.count) :
    Same (S ∩ A.patch i) (extDeriv A.blended) (extDeriv (A.localForm i)) :=
  (A.agrees h hg i).exterior
    (fun _ hx => (A.smooth_blended h hc hx.1).differentiableAt one_ne_zero)
    (fun _ hx => (A.smooth_local h hx.2).differentiableAt one_ne_zero)

theorem covered {q : ℕ} (h : A.Smooth) (hc : A.Covers S) {ω η : Field q m}
    (hs : ∀ i, Same (S ∩ A.patch i) ω η) : Same S ω η := by
  intro k g x hx hy
  obtain ⟨i,hi⟩ := hc (g x) hy.self_of_nhds
  exact hs i k g x hx (hy.and (hx.continuousAt.eventually ((A.open_patch h i).mem_nhds hi)))

end Charts

end SharpPeriods.Forms
