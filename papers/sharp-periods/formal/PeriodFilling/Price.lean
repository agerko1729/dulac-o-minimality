module

public import PeriodFilling.Compose
public import PeriodStokes.Defined
public import PeriodCycles.Maps

@[expose] public section

/-!
# Costs of affine and semialgebraic singular simplices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Chains Cycles.Transport Cycles.Transport.Flags
open Triangulating (lin_comp)
open Elementary
open Volumes hiding Fits
open scoped Classical

variable {n m p k : ℕ} {N : Budget} {α : Type} [Fintype α]

theorem std_low {u : RealSpace k → Vector α} (hu : LinearSlot u) (ha : Fits N p (Fintype.card α)) :
    Low N (p+2) (fun z => u z ∈ std α) := by
  have h₁ := Low.all ha (fun i => Low.le (Rep.const 0 1) (hu i) (one_le_height N p))
  have h₂ := Low.eq (Rep.sum hu) (Rep.const 1 1) (one_le_height N p)
  exact h₁.both h₂

theorem affine_price (v : Fin (n+1) → Vector α) (hn : Fits N p (n+1)) :
    Priced N (p+3) (affine v) := by
  constructor
  intro k u w hu hw
  have hs := std_low hu (by simpa using hn)
  have ha : LinearSlot (fun z => ∑ i, u z i • v i) := by
    intro j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Nat.add_zero] using
      Rep.sum (fun i => (hu i).mul (Rep.const (v i j) 0))
  refine (hs.both (hw.eqv (p := p+1) ha)).iff (fun z => ?_)
  constructor
  · rintro ⟨hz,he⟩
    obtain ⟨x,hx⟩ := Stokes.coord_exists _ hz
    rw [hx] at he
    exact ⟨x,hx,he⟩
  · rintro ⟨x,hx,he⟩
    rw [hx]
    exact ⟨Stokes.coord_mem x,he⟩

theorem flat_price {σ : Simp (Delta m) n} (h : Flat σ) (hn : Fits N p (n+1)) :
    Priced N (p+3) (coordinates m ∘ σ) := by
  obtain ⟨v,hv⟩ := h
  change Priced _ _ ((coordinates m).comp σ)
  rw [hv]
  exact affine_price v hn

theorem graph_price {σ : Simp (RealSpace m) n}
    (hs : Low N p (· ∈ mapGraph (simplex n) (sample σ))) (hn : Fits N p (n+1)) :
    Priced N (p+3) σ := by
  constructor
  intro k u v hu hv
  have ht : PolyMap (fun z => Fin.tail (u z)) 1 := Tests.of_rep (fun i => hu i.succ)
  have hh := hs.linear (ht.append (Tests.of_rep hv))
  refine ((std_low hu (by simpa using hn)).both (hh.widen (by omega))).iff (fun z => ?_)
  rw [mem_mapGraph]
  constructor
  · rintro ⟨h₁,_,h₃⟩
    obtain ⟨x,hx⟩ := Stokes.coord_exists _ h₁
    rw [hx,sample,Stokes.coord_tail] at h₃
    exact ⟨x,hx,h₃⟩
  · rintro ⟨x,hx,hy⟩
    rw [hx,sample,Stokes.coord_tail]
    exact ⟨Stokes.coord_mem x,(exit x).property,hy⟩

theorem price_graph {σ : Simp (RealSpace m) n} (h : Priced N p σ) :
    Signs (mapGraph (simplex n) (sample σ)) (height N p) := by
  have hu : LinearSlot (fun z : RealSpace (n+m) => bary (initial z)) :=
    fun i => lin_comp (Cycles.Polynomial.bary_rep i) ((Copy.left n m).poly le_rfl)
  have hh := h.test hu (LinearSlot.copy (Copy.right n m))
  change Low N p (· ∈ mapGraph (simplex n) (sample σ))
  refine hh.iff (fun z => ?_)
  change (∃ x, bary (initial z) = coordinates n x ∧ suffix z = σ x) ↔ _
  constructor
  · rintro ⟨x,hx,hy⟩
    have he : initial z = Fin.tail (coordinates n x) := by rw [← hx,bary,Fin.tail_cons]
    have hi : initial z ∈ simplex n := he.symm ▸ (exit x).property
    refine ⟨hi,?_⟩
    rwa [he,sample,Stokes.coord_tail]
  · rintro ⟨hx,hy⟩
    refine ⟨enter ⟨_,hx⟩,(Stokes.coord_enter ⟨initial z,hx⟩).symm,?_⟩
    rwa [sample,asDelta_mem hx] at hy

end SharpPeriods.Filling
