module

public import PeriodStokes.Description
public import PeriodCycles.Integral

@[expose] public section

/-!
# Semialgebraic simplices with arbitrary finite coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Stokes

open SharpLN.LN Set MeasureTheory Cycles Volumes Filter
open scoped Topology

open Description Chains Transport.Flags Boxes

variable {α β : Type} [Fintype α] [Fintype β] {m n k : ℕ}

structure Defined (σ : Delta n → Vector α) : Prop where
  graph : ∀ {l : ℕ} {u : RealSpace l → RealSpace (n+1)} {v : RealSpace l → Vector α},
    Tuple u → Tuple v → Described (fun z => ∃ x, u z = coordinates n x ∧ v z = σ x)

theorem std_described {u : RealSpace k → Vector α} (hu : Tuple u) :
    Described (fun z => u z ∈ std α) :=
  (Described.all (fun i => (Poly.const 0).le (hu i))).both ((Poly.sum hu).eqv (Poly.const 1))

theorem coord_mem (x : Delta n) : coordinates n x ∈ std (Fin (n+1)) :=
  ⟨x.weights_nonneg,x.total_of_fintype⟩

theorem coord_enter (x : simplex n) : coordinates n (enter x) = bary x := funext (enter_weights x)

theorem coord_tail (x : Delta n) : asDelta (Fin.tail (coordinates n x)) = x := by
  change asDelta (exit x).val = x
  rw [asDelta_mem (exit x).property]
  exact (chart n).apply_symm_apply x

theorem coord_exists (u : RealSpace (n+1)) (hu : u ∈ std (Fin (n+1))) :
    ∃ x, u = coordinates n x :=
  ⟨baryPoint u hu.1 hu.2,funext (fun _ => (bary_weights u hu.1 hu.2 _).symm)⟩

theorem defined_coords (n : ℕ) : Defined (coordinates n) := by
  constructor
  intro _ u v hu hv
  refine ((std_described hu).both (hv.eqv hu)).of_iff (fun z => ?_)
  constructor
  · rintro ⟨h,hv⟩
    obtain ⟨x,hx⟩ := coord_exists _ h
    exact ⟨x,hx,hv.trans hx⟩
  · rintro ⟨x,h,h'⟩
    exact ⟨h.symm ▸ coord_mem x,h'.trans h.symm⟩

omit [Fintype α] in
theorem Defined.comp {σ : Delta n → Vector α} (h : Defined σ)
    {τ : Delta m → Delta n} (hτ : Defined (coordinates n ∘ τ)) : Defined (σ ∘ τ) := by
  constructor
  intro k u v hu hv
  have he : Described (fun z => ∃ w : RealSpace (n+1),
      (∃ x, u z = coordinates m x ∧ w = coordinates n (τ x)) ∧
      ∃ y, w = coordinates n y ∧ v z = σ y) :=
    Described.ex (fun hp hw => (hτ.graph (hu.pre hp) hw).both (h.graph hw (hv.pre hp)))
  refine he.of_iff (fun z => ?_)
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,y,hy,hv'⟩
    exact ⟨x,hx,hv'.trans (congrArg σ ((coordinates_emb n).injective hy.symm))⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨_,⟨x,hx,rfl⟩,τ x,rfl,hy⟩

def Relation (P : Vector α → Vector β → Prop) : Prop :=
  ∀ {l : ℕ} {u : RealSpace l → Vector α} {v : RealSpace l → Vector β},
    Tuple u → Tuple v → Described (fun z => P (u z) (v z))

omit [Fintype β] in
theorem Defined.along {σ : Delta n → Vector α} (h : Defined σ) {P : Vector α → Vector β → Prop}
    (hP : Relation P) {τ : Delta n → Vector β} (he : ∀ x y, P (σ x) y ↔ y = τ x) : Defined τ := by
  constructor
  intro k u v hu hv
  have hc : Described (fun z => ∃ w : Vector α, (∃ x, u z = coordinates n x ∧ w = σ x) ∧ P w (v z)) :=
    Described.ex (fun hp hw => (h.graph (hu.pre hp) hw).both (hP hw (hv.pre hp)))
  refine hc.of_iff (fun z => ?_)
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,ht⟩
    exact ⟨x,hx,(he _ _).mp ht⟩
  · rintro ⟨x,hx,hy⟩
    exact ⟨_,⟨x,hx,rfl⟩,(he _ _).mpr hy⟩

end SharpPeriods.Stokes
