module

public import PeriodStokes.Defined
public import PeriodStokes.Boundary

@[expose] public section

/-!
# Comparing barycentric and independent graph coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Description Chains Transport.Flags Boxes

variable {n m : ℕ} {X : Type} [TopologicalSpace X] {f : C(X,RealSpace m)} {σ : Simp X n}

theorem tuple_bary {k : ℕ} {u : RealSpace k → RealSpace n} (hu : Tuple u) : Tuple (bary ∘ u) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [bary] using (Poly.const 1).sub (Poly.sum hu)
  · simpa [bary] using hu j

theorem defined_of_tame (h : σ ∈ tame f n) : Defined (f ∘ σ) := by
  constructor
  intro k u v hu hv
  have ht : Tuple (fun z => Fin.tail (u z)) := fun i => hu i.succ
  have hd : Described (fun z => z ∈ mapGraph (simplex n) (sample (f.comp σ))) := h
  have he := (std_described hu).both (hd.pull (ht.append hv))
  refine he.of_iff (fun z => ?_)
  rw [mem_mapGraph]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨x,hx⟩ := coord_exists _ h₁
    rw [hx,sample,coord_tail] at h₃
    exact ⟨x,hx,h₃⟩
  · rintro ⟨x,hx,hy⟩
    rw [hx,sample,coord_tail]
    exact ⟨coord_mem x,(exit x).property,hy⟩

theorem tame_of_defined (h : Defined (f ∘ σ)) : σ ∈ tame f n := by
  have hp := h.graph (tuple_bary (Tuple.copy (Copy.left n m))) (Tuple.copy (Copy.right n m))
  change Described (fun z => z ∈ mapGraph (simplex n) (sample (f.comp σ)))
  refine hp.of_iff (fun z => ?_)
  change (∃ x, bary (initial z) = coordinates n x ∧ suffix z = f (σ x)) ↔ _
  constructor
  · rintro ⟨x,hx,hy⟩
    have he : initial z = Fin.tail (coordinates n x) := by rw [← hx,bary,Fin.tail_cons]
    have hi : initial z ∈ simplex n := he.symm ▸ (exit x).property
    refine ⟨hi,?_⟩
    rw [he,sample,coord_tail]
    exact hy
  · rintro ⟨hx,hy⟩
    refine ⟨enter ⟨_,hx⟩,(coord_enter ⟨initial z,hx⟩).symm,?_⟩
    rwa [sample,asDelta_mem hx] at hy

theorem tame_iff : σ ∈ tame f n ↔ Defined (f ∘ σ) := ⟨defined_of_tame,tame_of_defined⟩

theorem defined_face {α : Type} [Fintype α] {σ : Simp X (n+1)} {u : X → Vector α}
    (h : Defined (u ∘ σ)) (i : Fin (n+2)) : Defined (u ∘ face σ i) := by
  apply h.comp (τ := front i)
  have hf : Defined (coordinates (n+1) ∘ (ContinuousMap.id (Delta (n+1)))) := defined_coords _
  exact defined_of_tame (tame_face (tame_of_defined hf) i)

end SharpPeriods.Stokes
