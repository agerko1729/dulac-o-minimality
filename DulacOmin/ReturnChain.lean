module

public import Dulac.Dynamics.Transitions
public import Hilbert16.Geometry

@[expose] public section

/-!
# Bounded chains of monotone orbit segments

A chain of depth `n` has between one and `2^n` legs. The interior
of each leg and all the joints must lie in the prescribed set.
The pasting proof adapts `Dulac.Surface.Runs.trans` in Alex Gerko's
Hilbert16 supplement, `Dulac/Dynamics/Transitions.lean`.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface Hilbert16.Geometry

namespace DulacOmin.Returns

structure Segment (X : Plane → Plane) (H : Set Plane) (γ : ℝ → Plane) (a b : ℝ) : Prop where
  lt : a < b
  deriv : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t
  regular : ∀ t ∈ Icc a b, X (γ t) ≠ 0
  inside : ∀ t ∈ Ioo a b, γ t ∈ H

def Travel (X : Plane → Plane) (H : Set Plane) (x y : Plane) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y

def Marked (X : Plane → Plane) (H : Set Plane) (x y z : Plane) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ z ∈ γ '' Icc 0 t

variable {X : Plane → Plane} {H : Set Plane} {x y z : Plane} {γ : ℝ → Plane}
  {a b c d : ℝ}

theorem Segment.restrict (h : Segment X H γ a b) (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b) :
    Segment X H γ c d :=
  ⟨hcd, fun _ hx => h.deriv _ (Icc_subset_Icc hc hd hx),
    fun _ hx => h.regular _ (Icc_subset_Icc hc hd hx), fun _ hx => h.inside _ (Ioo_subset_Ioo hc hd hx)⟩

theorem Marked.travel (h : Marked X H x y z) : Travel X H x y := by
  obtain ⟨t,γ,h,h₀,h₁,_⟩ := h
  exact ⟨t,γ,h,h₀,h₁⟩

theorem Travel.first (h : Travel X H x y) : Marked X H x y x := by
  obtain ⟨t,γ,h,h₀,h₁⟩ := h
  exact ⟨t,γ,h,h₀,h₁,0,left_mem_Icc.mpr h.lt.le,h₀⟩

theorem Travel.last (h : Travel X H x y) : Marked X H x y y := by
  obtain ⟨t,γ,h,h₀,h₁⟩ := h
  exact ⟨t,γ,h,h₀,h₁,t,right_mem_Icc.mpr h.lt.le,h₁⟩

theorem Travel.paste (h : Travel X H x z) (k : Travel X H z y) (hz : z ∈ H) :
    Marked X H x y z := by
  obtain ⟨a,u,hu,h₀,h₁⟩ := h
  obtain ⟨b,v,hv,h₂,h₃⟩ := k
  have ha := hu.lt
  have hb := hv.lt
  let w (t : ℝ) := if t ≤ a then u t else v (t-a)
  have hl {t : ℝ} (ht : t ≤ a) : w t = u t := ite_eq_left ht
  have hr {t : ℝ} (ht : a ≤ t) : w t = v (t-a) := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hl le_rfl, sub_self, h₁, h₂]
    exact ite_eq_right ht'.not_ge
  have hshift (t : ℝ) (ht : t ∈ Icc a (a+b)) :
      HasDerivAt (fun s => v (s-a)) (X (w t)) t := by
    rw [hr ht.1]
    exact (hv.deriv _ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩).comp_sub_const t a
  have hd (t) (ht : t ∈ Icc 0 (a+b)) : HasDerivAt w (X (w t)) t := by
    rcases lt_trichotomy t a with hta | rfl | hat
    · rw [hl hta.le]
      exact (hu.deriv t ⟨ht.1, hta.le⟩).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hta) fun _ h => hl h.le)
    · have hright : HasDerivWithinAt w (X (w t)) (Ici t) t :=
        (hshift t ⟨le_rfl, ht.2⟩).hasDerivWithinAt.congr_of_mem (fun _ h => hr h) (mem_Ici.mpr le_rfl)
      have hleft : HasDerivWithinAt w (X (w t)) (Iic t) t := by
        rw [hl le_rfl]
        exact (hu.deriv t ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr_of_mem
          (fun _ h => hl h) (mem_Iic.mpr le_rfl)
      exact (hleft.union hright).hasDerivAt (by simp)
    exact (hshift t ⟨hat.le, ht.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hat) fun _ h => hr h.le)
  refine ⟨a+b,w,⟨add_pos ha hb, hd, ?_, ?_⟩,(hl ha.le).trans h₀,?_,
    a,⟨ha.le,le_add_of_nonneg_right hb.le⟩,(hl le_rfl).trans h₁⟩
  · intro t ht
    rcases le_total t a with h | h
    · rw [hl h]; exact hu.regular _ ⟨ht.1,h⟩
    rw [hr h]; exact hv.regular _ ⟨sub_nonneg.mpr h,by linarith [ht.2]⟩
  · intro t ht
    rcases lt_trichotomy t a with h | rfl | h
    · rw [hl h.le]; exact hu.inside _ ⟨ht.1,h⟩
    · rwa [hl le_rfl, h₁]
    rw [hr h.le]; exact hv.inside _ ⟨sub_pos.mpr h,by linarith [ht.2]⟩
  rw [hr (le_add_of_nonneg_right hb.le), add_sub_cancel_left, h₃]

def Leg (X : Plane → Plane) (H : Set Plane) (x y : Plane) : Prop :=
  ∃ i : Bool, Runs X {p | (p ∈ H ∨ p = x ∨ p = y) ∧ axis i (X p) ≠ 0} x y

theorem Leg.travel (h : Leg X H x y) : Travel X H x y := by
  obtain ⟨i,t,γ,ht,h₀,h₁,hd⟩ := h
  let l := axis i
  have hne {a b} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) : γ a ≠ γ b := by
    intro he
    have hv (s) (hs : s ∈ Icc a b) :=
      l.hasFDerivAt.comp_hasDerivAt s (hd s (Icc_subset_Icc ha hb hs)).1
    obtain ⟨s, hs, hz⟩ := exists_hasDerivAt_eq_zero hab
      (fun s h => (hv s h).continuousAt.continuousWithinAt) (congrArg l he)
      (fun s h => hv s (Ioo_subset_Icc_self h))
    exact (hd s ⟨ha.trans hs.1.le,hs.2.le.trans hb⟩).2.2 hz
  refine ⟨t,γ,⟨ht, fun s hs => (hd s hs).1, ?_, ?_⟩,h₀,h₁⟩
  · intro s hs hz
    exact (hd s hs).2.2 (by rw [hz, map_zero])
  intro s hs
  rcases (hd s (Ioo_subset_Icc_self hs)).2.1 with hh | hh | hh
  · exact hh
  · exact (hne le_rfl hs.1 hs.2.le (h₀.trans hh.symm)).elim
  exact (hne hs.1.le hs.2 le_rfl (hh.trans h₁.symm)).elim

theorem Segment.leg (h : Segment X H γ a b) (i : Bool)
    (hcoord : ∀ t ∈ Icc a b, axis i (X (γ t)) ≠ 0) : Leg X H (γ a) (γ b) := by
  refine ⟨i, b-a, fun s => γ (s+a), sub_pos.mpr h.lt, by simp, by simp, fun s hs => ?_⟩
  have ht : s+a ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(h.deriv _ ht).comp_add_const s a, ?_, hcoord _ ht⟩
  rcases ht.1.eq_or_lt with he | hl
  · exact .inr (.inl (congrArg γ he.symm))
  rcases ht.2.eq_or_lt with he | hr
  · exact .inr (.inr (congrArg γ he))
  exact .inl (h.inside _ ⟨hl,hr⟩)

def Chain (X : Plane → Plane) (H : Set Plane) : ℕ → Plane → Plane → Prop
  | 0, x, y => Leg X H x y
  | n+1, x, y => Chain X H n x y ∨ ∃ z ∈ H, Chain X H n x z ∧ Chain X H n z y

theorem Chain.travel {n : ℕ} (h : Chain X H n x y) : Travel X H x y := by
  induction n generalizing x y with
  | zero => exact Leg.travel h
  | succ n ih =>
    rcases h with h | ⟨z,hz,h,k⟩
    · exact ih h
    exact ((ih h).paste (ih k) hz).travel

theorem Chain.next {n : ℕ} (h : Chain X H n x y) : Chain X H (n+1) x y := .inl h

theorem Chain.mono {m n : ℕ} (h : Chain X H n x y) (hn : n ≤ m) : Chain X H m x y := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m hn ih => exact ih.next

theorem Leg.chain (h : Leg X H x y) (n : ℕ) : Chain X H n x y :=
  Chain.mono (n := 0) h (Nat.zero_le n)

theorem Chain.join {n : ℕ} (h : Chain X H n x z) (k : Chain X H n z y) (hz : z ∈ H) :
    Chain X H (n+1) x y := .inr ⟨z,hz,h,k⟩

end DulacOmin.Returns
