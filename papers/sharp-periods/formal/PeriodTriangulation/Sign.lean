module

public import PeriodTriangulation.Pattern
public import PeriodTriangulation.Linear

@[expose] public section

/-!
# Sign invariance across a band

The midpoint decides the sign throughout a
nonempty open band. At either endpoint use the
corresponding section test.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits

open MvPolynomial

variable {a m d : ℕ} {s : Finset (RPoly (a+(m+1)))}

theorem positive_on {D : Set ℝ} (hD : IsPreconnected D) {f : ℝ → ℝ} (hf : ContinuousOn f D)
    (hz : ∀ x ∈ D, f x ≠ 0) {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) : 0 < f u ↔ 0 < f v := by
  have go : ∀ x ∈ D, ∀ y ∈ D, 0 < f x → 0 < f y := by
    intro x hx y hy h
    by_contra! h'
    obtain ⟨z,hz',he⟩ := hD.intermediate_value hy hx hf ⟨h',h.le⟩
    exact hz z hz' he
  exact ⟨go u hu v hv,go v hv u hu⟩

namespace Sheet

variable {c : Sheet m s d} {x y : c.base} {i : ℕ} {u v : ℝ} {p : RPoly (a+(m+1))}

theorem at_midpoint (hp : p ∈ s) (hu : u ∈ Ioo (c.heights.val i x) (c.heights.val (i+1) x)) :
    0 < eval (c.axis.place x.val u) p ↔
      0 < eval (c.axis.place x.val (mark (fun l => c.heights.val l x) i true)) p := by
  by_cases h : p ∈ c.active
  · have hc : Continuous (fun z => eval (c.axis.place x.val z) p) :=
      continuous_iff_continuousAt.mpr (fun z => (c.axis.jet_deriv p 0 x.val z).continuousAt)
    have hz : ∀ z ∈ Ioo (c.heights.val i x) (c.heights.val (i+1) x), eval (c.axis.place x.val z) p ≠ 0 := by
      intro z hz' he
      obtain ⟨k,_,rfl⟩ := c.active_root x p h (c.heights.layer_sub i x ⟨hz'.1.le,hz'.2.le⟩) he
      exact c.heights.gap x i (k+1) hz'
    exact positive_on isPreconnected_Ioo hc.continuousOn hz hu
      (mark_inside (fun l => c.heights.val l x) (i := i) (hu.1.trans hu.2))
  · rw [c.inactive x p hp h,c.inactive x p hp h]

theorem Pattern.sign (h : c.Pattern x y) (hi : i ≤ c.order)
    (hu : u ∈ c.heights.layer i x) (hv : v ∈ c.heights.layer i y)
    (hl : u = c.heights.val i x ↔ v = c.heights.val i y)
    (hr : u = c.heights.val (i+1) x ↔ v = c.heights.val (i+1) y)
    (hp : p ∈ s) : 0 < eval (c.axis.place x.val u) p ↔ 0 < eval (c.axis.place y.val v) p := by
  by_cases h₁ : u = c.heights.val i x
  · rw [hl.mp h₁,h₁]
    exact h.at_mark i (by omega) false p hp
  by_cases h₂ : u = c.heights.val (i+1) x
  · rw [hr.mp h₂,h₂]
    exact h.at_mark (i+1) (by omega) false p hp
  have hx := at_midpoint hp ⟨lt_of_le_of_ne' hu.1 h₁,lt_of_le_of_ne hu.2 h₂⟩
  have hy := at_midpoint hp ⟨lt_of_le_of_ne' hv.1 (mt hl.mpr h₁),lt_of_le_of_ne hv.2 (mt hr.mpr h₂)⟩
  exact hx.trans ((h.at_mark _ (by omega) true p hp).trans hy.symm)

end Sheet

namespace Levels

variable {X : Type*} [TopologicalSpace X] {k i : ℕ} {H J : Levels X k} {x : X} {u v : ℝ}

theorem Aligned.band (h : H.Aligned J) (hi : i ≤ k) (hu : u ∈ H.layer i x)
    (hv : H.couples J x u v) : H.link J i x u v := by
  obtain ⟨w,hw⟩ := between.exists_right hu (J.step i x)
  have he := h.unique hv ⟨i,hi,hw⟩
  rwa [he]

theorem Aligned.section_iff (h : H.Aligned J) (hv : H.couples J x u v) (hi : i ≤ k+1) :
    u = H.val i x ↔ v = J.val i x := by
  have ht : H.couples J x (H.val i x) (J.val i x) := by
    cases i with
    | zero => exact ⟨0,Nat.zero_le _,between.left (H.step _ _) (J.step _ _)⟩
    | succ i => exact ⟨i,by omega,between.right (H.step _ _) (J.step _ _)⟩
  constructor
  · rintro rfl
    exact h.unique hv ht
  · rintro rfl
    exact h.symm.unique hv.symm ht.symm

end Levels


end SharpPeriods.Triangulating
