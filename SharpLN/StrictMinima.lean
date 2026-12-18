module

public import SharpLN.Fibers
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.LocalExtr

/-!
# Persistence of strict local minima under perturbations

We work with finite samples, without assuming the minima form a
finite set. Properness gives a minimum on a small closed ball. The
comparison on the sphere persists uniformly by compactness.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Minima

open Set Metric Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] [ProperSpace X]

def strict (f : X → ℝ) : Set X := {x | ∀ᶠ y in 𝓝[≠] x, f x < f y}

/-- The perturbed minimum need not be strict. -/
theorem persists {p : ℝ → X → ℝ} (hc : Continuous (Function.uncurry p))
    {x : X} (hx : x ∈ strict (p 0)) {U : Set X} (hu : U ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ y ∈ U, IsLocalMin (p t) y := by
  have hs : ∀ᶠ y in 𝓝 x, y ≠ x → p 0 x < p 0 y :=
    eventually_nhdsWithin_iff.mp hx
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu hs)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ sphere x r, p t x < p t y := by
    apply (isCompact_sphere x r).eventually_forall_of_forall_eventually
    intro y hy
    have hd : dist y x = r := mem_sphere.mp hy
    have hne : y ≠ x := dist_pos.mp (hd.symm ▸ hr)
    have hlt := (hb (mem_closedBall.mpr hd.le)).2 hne
    have hl : Continuous (fun z : ℝ × X => p z.1 x) :=
      hc.comp (continuous_fst.prodMk continuous_const)
    exact hl.continuousAt.eventually_lt hc.continuousAt hlt
  filter_upwards [he] with t ht
  have hct : Continuous (p t) := hc.comp (continuous_const.prodMk continuous_id)
  have hxr : x ∈ closedBall x r := mem_closedBall_self hr.le
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn ⟨x, hxr⟩ hct.continuousOn
  have hys : y ∈ ball x r := by
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy) ?_)
    intro heq
    exact (ht y (mem_sphere.mpr heq)).not_ge (hmin hxr)
  exact ⟨y, (hb hy).1, hmin.isLocalMin (closedBall_mem_nhds_of_mem hys)⟩

/-- A uniform bound at positive perturbation parameters controls all
strict local minima of the unperturbed function, including degenerate ones. -/
theorem count {p : ℝ → X → ℝ} (hc : Continuous (Function.uncurry p)) {N : ℕ}
    (hn : ∀ t > 0, {x | IsLocalMin (p t) x}.encard ≤ (N : ℕ∞)) :
    (strict (p 0)).encard ≤ N := by
  classical
  apply ENat.forall_natCast_le_iff_le.mp
  intro n h
  obtain ⟨x, hx, hi⟩ := (le_encard_iff_exists_fin_injective _ n).mp h
  obtain ⟨U, hU, hd⟩ := (finite_range x).t2_separation
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin n, ∃ y ∈ U (x i), IsLocalMin (p t) y :=
    eventually_all.mpr fun i => persists hc (hx i) ((hU _).2.mem_nhds (hU _).1)
  obtain ⟨t, ht, he⟩ := (eventually_mem_nhdsWithin.and
    (hnear.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).exists
  choose y hy hm using he
  refine le_trans ((le_encard_iff_exists_fin_injective _ n).mpr ⟨y, hm, ?_⟩) (hn t ht)
  intro i j hij
  by_contra hne
  have hdis := hd (mem_range_self i) (mem_range_self j) (hi.ne hne)
  exact Set.disjoint_left.mp hdis (hy i) (hij.symm ▸ hy j)

end SharpLN.Minima
