module

public import SharpLN.Primitive
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Single-valued limits of height graphs (§8.1)

A common local Lipschitz bound on the heights passes to the limit
by considering the product of each approximant with itself.
Approximating bases may vary, provided each point of the desired
base belongs to them eventually. No values are prescribed at its
frontier.
-/

namespace SharpLN.Presentation

open LN Filtration Set TopologicalSpace Filter
open scoped Topology NNReal

set_option autoImplicit false

noncomputable section

variable {n : ℕ} {I : Type*} {l : Filter I} [l.NeBot]
variable {p : I → Compact (n+1)} {L : Compact (n+1)} {U : Set (RealSpace n)}

private theorem init_cont : Continuous (Fin.init : RealSpace (n+1) → RealSpace n) :=
  continuous_pi fun i => continuous_apply i.castSucc

/-- Pairwise condition on heights, even when the sets are not
known to be graphs outside the neighborhood. -/
def HeightBound (U : Set (RealSpace n)) (c : ℝ≥0) (K : Compact (n+1)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, Fin.init x ∈ U → Fin.init y ∈ U →
    dist (x (Fin.last n)) (y (Fin.last n)) ≤ c * dist (Fin.init x) (Fin.init y)

theorem height_limit (ht : Tendsto p l (𝓝 L)) (hU : IsOpen U) {c : ℝ≥0}
    (h : ∀ᶠ i in l, HeightBound U c (p i)) : HeightBound U c L := by
  let V : Set (RealSpace (n+1) × RealSpace (n+1)) :=
    {z | Fin.init z.1 ∈ U ∧ Fin.init z.2 ∈ U ∧
      (c:ℝ)*dist (Fin.init z.1) (Fin.init z.2) < dist (z.1 (Fin.last n)) (z.2 (Fin.last n))}
  have hV : IsOpen V := by
    have h₁ : Continuous (fun z : RealSpace (n+1) × RealSpace (n+1) => Fin.init z.1) :=
      init_cont.comp continuous_fst
    have h₂ : Continuous (fun z : RealSpace (n+1) × RealSpace (n+1) => Fin.init z.2) :=
      init_cont.comp continuous_snd
    refine (hU.preimage h₁).inter ((hU.preimage h₂).inter (isOpen_lt
      (continuous_const.mul (h₁.dist h₂)) ?_))
    fun_prop
  have hp := (Compacts.continuous_prod.tendsto (L, L)).comp (ht.prodMk_nhds ht)
  intro x hx y hy hxu hyu
  by_contra! he
  have hw : ((↑(L ×ˢ L) : Set (RealSpace (n+1) × RealSpace (n+1))) ∩ V).Nonempty :=
    ⟨(x,y), ⟨hx, hy⟩, hxu, hyu, he⟩
  have hh := hp.eventually ((Compacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hw)
  obtain ⟨i, hi, ⟨a,b⟩, ⟨ha,hb⟩, ha', hb', hlt⟩ := (h.and hh).exists
  exact not_lt.mpr (hi a ha b hb ha' hb') hlt

theorem sheet_limit (ht : Tendsto p l (𝓝 L))
    (hd : ∀ x ∈ U, ∀ᶠ i in l, x ∈ Fin.init '' (p i : Set (RealSpace (n+1))))
    (hl : ∀ x ∈ U, ∃ V : Set (RealSpace n), IsOpen V ∧ x ∈ V ∧
      ∃ c : ℝ≥0, ∀ᶠ i in l, HeightBound V c (p i)) :
    ∃ f : RealSpace n → ℝ, ContinuousOn f U ∧
      (L : Set (RealSpace (n+1))) ∩ Fin.init ⁻¹' U = sectionGraph U f := by
  classical
  have hproj (x : RealSpace n) (hx : x ∈ U) :
      ∃ z ∈ L, Fin.init z = x := by
    have he : ∀ᶠ i in l, ((p i : Set (RealSpace (n+1))) ∩ {z | Fin.init z = x}).Nonempty :=
      (hd x hx).mono fun _ h => h
    exact (Compacts.isClosed_inter_nonempty_of_isClosed
      (isClosed_eq init_cont continuous_const)).mem_of_tendsto ht he
  choose! z hz hz' using hproj
  let f (x : RealSpace n) := z x (Fin.last n)
  have he (w : RealSpace (n+1)) (hw : w ∈ L) (hu : Fin.init w ∈ U) :
      w (Fin.last n) = f (Fin.init w) := by
    obtain ⟨V, hv, hwv, c, hc⟩ := hl _ hu
    have h' := height_limit ht hv hc w hw (z (Fin.init w)) (hz _ hu) hwv
      (by rw [hz' _ hu]; exact hwv)
    rw [hz' _ hu, dist_self, mul_zero] at h'
    exact dist_eq_zero.mp (le_antisymm h' dist_nonneg)
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨V, hv, hxv, c, hc⟩ := hl _ hx
    have hf : LipschitzOnWith c f (U ∩ V) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy w hw
      have h' := height_limit ht hv hc (z y) (hz _ hy.1) (z w) (hz _ hw.1)
        (by rw [hz' _ hy.1]; exact hy.2) (by rw [hz' _ hw.1]; exact hw.2)
      rwa [hz' _ hy.1, hz' _ hw.1] at h'
    exact (hf.continuousOn x ⟨hx,hxv⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hv.mem_nhds hxv)))
  · ext w
    constructor
    · rintro ⟨hw, hu⟩
      exact ⟨hu, he w hw hu⟩
    · rintro ⟨hu, hw⟩
      have hh : w = z (Fin.init w) := by
        refine funext (Fin.lastCases hw (fun j => ?_))
        exact congrFun (hz' _ hu).symm j
      exact ⟨hh.symm ▸ hz _ hu, hu⟩

end

end SharpLN.Presentation
