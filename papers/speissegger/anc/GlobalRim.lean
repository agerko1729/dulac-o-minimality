module

public import GlobalOrbit

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.GlobalSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology Hilbert16 Hilbert16.Interior.Bridge
open CycleQuestion (Orbit Periodic)
variable {X : Plane → Plane} {C : Set Plane} {f : ℝ → Plane}

/-- Inside a vertical interval with zero horizontal velocity, freeze the
second component at its value along the given solution. Uniqueness for
the modified nonautonomous field keeps the abscissa constant. -/
theorem vertical_near (hd : ∀ t, HasDerivAt f (X (f t)) t) {t : ℝ} (hr : ContDiffAt ℝ 1 X (f t))
    (hi : (f t).2 ∈ interior {y | (X ((f t).1,y)).1 = 0}) :
    ∀ᶠ s in 𝓝 t, (X (f s)).1 = 0 := by
  let g := fun s => ((f t).1,(f s).2)
  have he : g t = f t := rfl
  have cg : ContinuousAt g t := continuousAt_const.prodMk (hd t).continuousAt.snd
  obtain ⟨K,U,hU,hK⟩ := hr.exists_lipschitzOnWith
  have hnear : ∀ᶠ s in 𝓝 t, f s ∈ U ∧ g s ∈ U ∧ (X (g s)).1 = 0 :=
    inter_mem ((hd t).continuousAt hU) (inter_mem (cg (he.symm ▸ hU))
      ((hd t).continuousAt.snd (mem_interior_iff_mem_nhds.mp hi)))
  obtain ⟨a,b,ht,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let V := fun s z => ((X z).1,(X (f s)).2)
  have hv (s : ℝ) : LipschitzOnWith K (V s) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change max (dist (X x).1 (X y).1) (dist (X (f s)).2 (X (f s)).2) ≤ _
    rw [dist_self,max_eq_left dist_nonneg]
    exact (le_max_left _ _).trans (hK.dist_le_mul x hx y hy)
  have hh : EqOn f g (Ioo a b) := by
    apply ODE_solution_unique_of_mem_Ioo (v := V) (s := fun _ => U) (fun s _ => hv s) ht
    · exact fun s hs => ⟨hd s,(hab hs).1⟩
    · intro s hs
      have h₁ : V s (g s) = (0,(X (f s)).2) := Prod.ext (hab hs).2.2 rfl
      rw [h₁]
      exact ⟨(hasDerivAt_const _ _).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hd s)),(hab hs).2.1⟩
    exact he.symm
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [hh hs]
  exact (hab hs).2.2

theorem hits_rim (hX : COne.Regular X) (hc : Moving X C) :
    ∃ x ∈ C, (X x).1 = 0 ∧ (X x).2 ≠ 0 ∧ x.2 ∉ interior {y | (X (x.1,y)).1 = 0} := by
  have hC : Dulac.IsPeriodicOrbit X C := hc.1
  obtain ⟨p,hp,hp'⟩ := Geometry.stationary hC (Geometry.axis true)
  obtain ⟨q,hq,hq'⟩ := Geometry.stationary hC (Geometry.axis false)
  obtain ⟨f,hd,_,_,he⟩ := hC
  have hm (t) : f t ∈ C := he ▸ mem_range_self _
  have hv (t) := hX (f t) (hc.2 (hm t)).2
  let Z := {t | (X (f t)).1 = 0}
  have hz : IsClosed Z := isClosed_eq (continuous_iff_continuousAt.mpr
    (fun t => ((hv t).continuousAt.comp (hd t).continuousAt).fst)) continuous_const
  obtain ⟨a,ha⟩ := he.symm ▸ hp
  obtain ⟨b,hb⟩ := he.symm ▸ hq
  have h₁ : a ∈ Z := by change (X (f a)).1 = 0; rw [ha]; exact hp'
  have h₂ : b ∉ Z := by
    intro h
    change (X (f b)).1 = 0 at h
    rw [hb] at h
    exact (hc.2 hq).2 (Prod.ext h hq')
  by_contra! hh
  have ho : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hj : (X (f t)).2 ≠ 0 := fun h => (hc.2 (hm t)).2 (Prod.ext ht h)
    exact vertical_near hd (hv t) (hh _ (hm t) ht hj)
  exact h₂ ((show IsClopen Z from ⟨hz,ho⟩).eq_univ ⟨a,h₁⟩ ▸ mem_univ b)

end Speissegger.GlobalSections
