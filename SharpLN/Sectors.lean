module

public import SharpLN.SideSigns
public import SharpLN.RootProfiles
import Mathlib.Tactic.Linarith

/-!
# Lifting arbitrary sign profiles

The auxiliary test `X` guarantees a real root in each fiber.
Any point off the roots can be approached from a nearest root
without any intervening sign change. This also handles unbounded
sectors and nullified polynomials.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set Filter Polynomial
open scoped Topology

noncomputable section

variable {σ Y : Type*} {P : Finset (Family σ)} {d : ℕ}

structure Full (P : Finset (Family σ)) (d : ℕ) : Prop where
  axis : Polynomial.X ∈ P
  deg : ∀ p ∈ P, p.natDegree ≤ d
  der : ∀ p ∈ P, p.derivative ∈ P

theorem Full.iterates (h : Full P d) {p : Family σ} (hp : p ∈ P) (j : ℕ) :
    (derivative^[j] p) ∈ P := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact h.der _ ih

def realRoots (P : Finset (Family σ)) (x : σ → ℝ) : Finset ℝ :=
  P.biUnion fun p => (fiber p x).roots.toFinset

theorem realRoots_iff {x : σ → ℝ} {t : ℝ} :
    t ∈ realRoots P x ↔ ∃ p ∈ P, fiber p x ≠ 0 ∧ (fiber p x).eval t = 0 := by
  simp [realRoots, Polynomial.mem_roots', Polynomial.IsRoot]

theorem Full.origin (h : Full P d) (x : σ → ℝ) : 0 ∈ realRoots P x :=
  realRoots_iff.mpr ⟨X, h.axis, by simp [fiber]⟩

theorem real_mem {p : Family σ} {v : Y → σ → ℝ} {x : Y} {t : ℝ} :
    (t : ℂ) ∈ rootsAt p v x ↔ fiber p (v x) ≠ 0 ∧ (fiber p (v x)).eval t = 0 := by
  rw [mem_iff, specialize_real, specialize_eq]
  simp

theorem Full.derivatives (h : Full P d) {p : Family σ} (hp : p ∈ P)
    {x y : σ → ℝ} {s t : ℝ} (hs : profile P x s y t) (j : ℕ) :
    SignsEq ((derivative^[j] (fiber p x)).eval s) ((derivative^[j] (fiber p y)).eval t) := by
  simpa only [fiber, iterate_derivative_map] using hs _ (h.iterates hp j)

theorem Full.near_side (h : Full P d) {x y : σ → ℝ} {s t : ℝ} (hs : profile P x s y t) (e : ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), profile P x (s+e*a) y (t+e*a) := by
  refine (eventually_all_finset P).mpr fun p hp => ?_
  obtain ⟨r, hr, hm⟩ := side (fiber p x) (fiber p y) d
    (natDegree_map_le.trans (h.deg _ hp)) (natDegree_map_le.trans (h.deg _ hp))
    s t e (fun j _ => h.derivatives hp hs j)
  filter_upwards [Ioo_mem_nhdsGT hr] with a ha
  exact hm a ha a ha

theorem Full.interval (h : Full P d) {x : σ → ℝ} {a b c : ℝ}
    (ha : profile P x a x c) (hb : b ∈ Icc a c) : profile P x a x b :=
  fun p hp => thom (fiber p x) d (natDegree_map_le.trans (h.deg _ hp))
    (fun j _ => h.derivatives hp ha j) hb

private theorem gap {x : σ → ℝ} {r t : ℝ} (ht : r ≠ t)
    (hnear : ∀ z ∈ realRoots P x, dist r t ≤ dist z t)
    {a : ℝ} (ha : a ∈ Ioo 0 1) : profile P x (r+(t-r)*a) x t := by
  intro q hq
  by_cases h : fiber q x = 0
  · simp [h, SignsEq]
  let f (u : ℝ) := (fiber q x).eval (r+(t-r)*u)
  have hc : Continuous f :=
    (fiber q x).continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
  have he : f 1 = (fiber q x).eval t := by simp [f]
  have hn (u : ℝ) (hu : u ∈ Icc a 1) : f u ≠ 0 := by
    intro hz
    have hle := hnear _ (realRoots_iff.mpr ⟨q,hq,h,hz⟩)
    rw [Real.dist_eq, Real.dist_eq, show r+(t-r)*u-t = (r-t)*(1-u) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)] at hle
    have hpos : 0 < |r-t| := abs_pos.mpr (sub_ne_zero.mpr ht)
    exact (mul_lt_of_lt_one_right hpos (sub_lt_self _ (ha.1.trans_le hu.1))).not_ge hle
  rw [← he]
  change SignsEq (f a) (f 1)
  refine ⟨?_, iff_of_false (hn a ⟨le_rfl, ha.2.le⟩) (hn 1 ⟨ha.2.le, le_rfl⟩)⟩
  constructor
  · intro hh
    by_contra! hk
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' ha.2.le hc.continuousOn ⟨hk, hh.le⟩
    exact hn u hu hz
  · intro hh
    by_contra! hk
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc ha.2.le hc.continuousOn ⟨hk, hh.le⟩
    exact hn u hu hz

/-- A profile realized above one point is realized above any
point of the same connected base. -/
theorem System.transport [TopologicalSpace Y] [PreconnectedSpace Y] {v : Y → σ → ℝ}
    (H : System P v) (h : Full P d) (x y : Y) (t : ℝ) :
    ∃ s, profile P (v x) t (v y) s := by
  have hr := h.origin (v x)
  let r := closest (realRoots P (v x)) t
  obtain ⟨hm, hn⟩ := closest_spec (s := realRoots P (v x)) ⟨0, hr⟩ t
  obtain ⟨p, hp, hz⟩ := realRoots_iff.mp hm
  obtain ⟨s, _, hs⟩ := H.root_transport hp (real_mem.mpr hz) y
  change profile P (v x) r (v y) s at hs
  by_cases he : r = t
  · exact ⟨s, he ▸ hs⟩
  have hside := h.near_side hs (t-r)
  obtain ⟨a, ha, hf⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and hside).exists
  exact ⟨_, (gap he hn ha).symm.trans hf⟩

end
end SharpLN.Delineation
