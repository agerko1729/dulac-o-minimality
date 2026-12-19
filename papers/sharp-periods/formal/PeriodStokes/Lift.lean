module

public import PeriodStokes.Polyhedron
public import PeriodTriangulation.Input

@[expose] public section

/-!
# Lifting a null class supported in an embedded core
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open CategoryTheory Chains Transport Transport.Flags

variable {α β : Type} [Fintype α] [Fintype β] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y} {n : ℕ}

theorem lift_chain {e : C(X,Y)} (he : Topology.IsEmbedding e) {c : Chain Y n}
    (hc : c ∈ supports (within (range e) n)) : ∃ d : Chain X n, mapping e n d = c := by
  change c ∈ (push (fun σ : Simp X n => e.comp σ)).range
  rw [push_range]
  refine supports_mono ?_ hc
  intro σ hσ
  choose u hu using hσ
  have hv : e ∘ u = σ := funext hu
  have h : Continuous u := he.continuous_iff.mpr (hv.symm ▸ σ.continuous)
  exact ⟨⟨u,h⟩,ContinuousMap.ext (fun x => hu x)⟩

theorem reflect_cycle (e : pair A ⟶ pair B) (he : Function.Injective (underlying e))
    (hr : (underlying e) ⁻¹' B ⊆ A) {c : Chain X n} (h : IsCycle B n (mapping (underlying e) n c)) :
    IsCycle A n c := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary Y n _ ∈ _ at h
    rw [boundary_mapping] at h
    exact within_mono hr n (reflect_mapping he h)

theorem reflect_null (e : pair A ⟶ pair B) (he : Function.Injective (underlying e))
    (hr : (underlying e) ⁻¹' B ⊆ A) (hH : IsIso ((singular n).map e))
    {c : Chain X n} (h : residue B n (mapping (underlying e) n c) = 0) : residue A n c = 0 := by
  have hh : Represents B n (mapping (underlying e) n c) 0 := by rw [Represents,h,map_zero]
  obtain ⟨v,hv⟩ := (reflect_cycle e he hr hh.isCycle).represents
  have hm := hv.map e
  have hz : (singular n).map e v = 0 := image_injective B n (hm.symm.trans hh)
  have hv' : v = 0 := by
    have := hH
    apply (ModuleCat.mono_iff_injective ((singular n).map e)).mp inferInstance
    rw [hz,map_zero]
  rw [hv',Represents,map_zero] at hv
  exact hv

variable {u : X → Vector α} {v : Y → Vector β}

omit [Fintype α] [Fintype β] in
theorem Fills.map (e : pair A ⟶ pair B)
    (h : ∀ σ ∈ piecesAt u (n+1), (underlying e).comp σ ∈ piecesAt v (n+1))
    {c : Chain X n} (hc : Fills A u c) : Fills B v (mapping (underlying e) n c) := by
  obtain ⟨d,hd,hd'⟩ := hc
  refine ⟨mapping (underlying e) (n+1) d,supports_push h hd,?_⟩
  rw [boundary_mapping,← map_sub]
  refine supports_push ?_ hd'
  exact fun _ hσ x => Triangulating.maps_relative e (hσ x)

end SharpPeriods.Stokes
