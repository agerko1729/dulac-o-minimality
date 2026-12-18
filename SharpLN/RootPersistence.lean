module

public import SharpLN.RootDependence
public import Mathlib.Topology.ContinuousOn

/-!
# Persistence of complex polynomial roots

The product formula shows that a root persists under a small
perturbation with fixed degree, irrespective of its multiplicity.
The estimate is local and imposes no lower bound on root separation.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Polynomial Set Filter Metric
open scoped Topology

noncomputable section

private theorem lower {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (s : Multiset ℂ)
    (hs : ∀ w ∈ s, r ≤ dist w z) : r^s.card ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h : r ≤ ‖z-a‖ := by simpa [dist_comm a z, dist_eq_norm] using hs a (by simp)
    have h' := ih (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul h h' (pow_nonneg hr _) (norm_nonneg _)

theorem near_root (p : Polynomial ℂ) (z : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : ‖p.eval z‖ < ‖p.leadingCoeff‖ * r^p.natDegree) :
    ∃ w ∈ p.roots.toFinset, dist w z < r := by
  by_contra! hn
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul,
    (IsAlgClosed.splits p).natDegree_eq_card_roots] at h
  exact h.not_ge (mul_le_mul_of_nonneg_left
    (lower hr _ (fun w hw => hn w (Multiset.mem_toFinset.mpr hw))) (norm_nonneg _))

variable {X : Type*} [TopologicalSpace X] {p : X → Polynomial ℂ}

/-- The number of distinct roots need not be constant for persistence. -/
theorem persists {x : X} {z : ℂ} (hz : z ∈ (p x).roots.toFinset)
    (he : ContinuousAt (fun y => (p y).eval z) x)
    (hl : ContinuousAt (fun y => (p y).leadingCoeff) x)
    (hd : ∀ᶠ y in 𝓝 x, (p y).natDegree = (p x).natDegree)
    {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ (p y).roots.toFinset, w ∈ V := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  have hp : p x ≠ 0 := by intro h; simp [h] at hz
  have hz' : (p x).eval z = 0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hz)
  have h : ‖(p x).eval z‖ < ‖(p x).leadingCoeff‖ * r^(p x).natDegree := by
    rw [hz', norm_zero]
    exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)) (pow_pos hr _)
  filter_upwards [hd, he.norm.eventually_lt (hl.norm.mul continuousAt_const) h] with y hy hy'
  obtain ⟨w, hw, hn⟩ := near_root (p y) z hr.le (by rwa [hy])
  exact ⟨w, hw, hsub hn⟩

end
end SharpLN.Delineation
