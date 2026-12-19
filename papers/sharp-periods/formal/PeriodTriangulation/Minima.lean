module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Continuous selection between successive critical points

On a closed interval without interior critical points,
the absolute value has a unique minimizer. It varies
continuously even when the interval collapses.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open Set

abbrev line := Icc (-1 : ℝ) 1

namespace Minima

variable {f f' : ℝ → ℝ} {a b u v : ℝ}

def Picks (f : ℝ → ℝ) (a b u : ℝ) : Prop :=
  u ∈ Icc a b ∧ ∀ z ∈ Icc a b, |f u| ≤ |f z|

theorem picks_exists (h : a ≤ b) (hc : ContinuousOn f (Icc a b)) : ∃ u, Picks f a b u :=
  isCompact_Icc.exists_isMinOn ⟨a,le_rfl,h⟩ hc.abs

theorem injective (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hz : ∀ t ∈ Ioo a b, f' t ≠ 0) : InjOn f (Icc a b) := by
  have he : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    have hsub : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨z,hz',h⟩ := exists_hasDerivAt_eq_zero hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
      he (fun z h => hd z (hsub h))
    exact hz z (hsub hz') h
  intro x hx y hy h
  rcases lt_trichotomy x y with h' | h' | h'
  · exact (he x hx y hy h' h).elim
  · exact h'
  · exact (he y hy x hx h' h.symm).elim

theorem Picks.unique (hu : Picks f a b u) (hv : Picks f a b v)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) : u = v := by
  apply hi hu.1 hv.1
  have he := le_antisymm (hu.2 _ hv.1) (hv.2 _ hu.1)
  rcases abs_eq_abs.mp he with he | he
  · exact he
  · have hz : 0 ∈ f '' Icc a b := by
      rcases le_total (f u) 0 with h | h
      · exact isPreconnected_Icc.intermediate_value hu.1 hv.1 hf ⟨h,by linarith⟩
      · exact isPreconnected_Icc.intermediate_value hv.1 hu.1 hf ⟨by linarith,h⟩
    obtain ⟨z,hz,hfz⟩ := hz
    have h := hu.2 z hz
    rw [hfz,abs_zero] at h
    have h' := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    linarith

theorem Picks.root (hu : Picks f a b u) (hv : v ∈ Icc a b) (hz : f v = 0)
    (hi : InjOn f (Icc a b)) : v = u := by
  have h := hu.2 v hv
  rw [hz,abs_zero] at h
  exact hi hv hu.1 (hz.trans (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))).symm)

theorem picks_iff (h : a ≤ b) :
    Picks f a b u ↔ a ≤ u ∧ u ≤ b ∧ ∀ z, |f u| ≤ |f (max a (min b z))| := by
  refine ⟨fun h' => ⟨h'.1.1,h'.1.2,fun z => h'.2 _ ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩⟩,?_⟩
  rintro ⟨hl,hr,h'⟩
  refine ⟨⟨hl,hr⟩,fun z hz => ?_⟩
  simpa only [min_eq_right hz.2,max_eq_right hz.1] using h' z

variable {X : Type*} [TopologicalSpace X] {g : X → ℝ → ℝ} {l r : X → ℝ}

theorem picks_closed (h : ∀ x, l x ≤ r x) (hl : Continuous l) (hr : Continuous r)
    (hg : Continuous (Function.uncurry g)) :
    IsClosed {w : X × line | Picks (g w.1) (l w.1) (r w.1) w.2.val} := by
  have hc : Continuous (fun w : X × line => w.2.val) := continuous_subtype_val.comp continuous_snd
  have hL : Continuous (fun w : X × line => l w.1) := hl.comp continuous_fst
  have hR : Continuous (fun w : X × line => r w.1) := hr.comp continuous_fst
  simp_rw [picks_iff (h _)]
  apply (isClosed_le hL hc).inter
  apply (isClosed_le hc hR).inter
  change IsClosed {w : X × line | ∀ z, |g w.1 w.2.val| ≤ |g w.1 (max (l w.1) (min (r w.1) z))|}
  rw [ofPred_forall]
  refine isClosed_iInter (fun z => ?_)
  exact isClosed_le (hg.comp (continuous_fst.prodMk hc)).abs
    (hg.comp (continuous_fst.prodMk (hL.max (hR.min continuous_const)))).abs

theorem continuous_select (h : ∀ x, l x ≤ r x) (hl : Continuous l) (hr : Continuous r)
    (hg : Continuous (Function.uncurry g)) (hi : ∀ x, InjOn (g x) (Icc (l x) (r x)))
    {s : X → ℝ} (hs : ∀ x, Picks (g x) (l x) (r x) (s x)) (hb : ∀ x, s x ∈ line) :
    Continuous s := by
  let p : X → line := fun x => ⟨s x,hb x⟩
  have he : Function.graph p = {w : X × line | Picks (g w.1) (l w.1) (r w.1) w.2.val} := by
    ext ⟨x,y⟩
    change p x = y ↔ _
    refine ⟨fun h' => by subst y; exact hs x,fun h' => Subtype.ext ?_⟩
    exact (hs x).unique h' (hg.comp (continuous_const.prodMk continuous_id)).continuousOn (hi x)
  have hp := continuous_of_isClosed_graph (he.symm ▸ picks_closed h hl hr hg)
  exact continuous_subtype_val.comp hp

end Minima


end SharpPeriods.Triangulating
