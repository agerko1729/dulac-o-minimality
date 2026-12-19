module

public import PeriodFilling.Transform
public import PeriodFilling.Adapted
public import PeriodStokes.Lift

@[expose] public section

/-!
# Filling inside a single subcomplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Filling

open Set Cycles Cycles.Chains Cycles.Transport

open Transport.Flags
open scoped Classical

variable {α : Type} [Fintype α] {n : ℕ}

def Solution (σ : Simp (Vector α) (n+1)) (c : Chain (Delta (n+1)) n)
    (b : Chain (Delta (n+1)) (n+1)) :=
  boundary _ n b = c ∧ mapping σ (n+1) b ∈ supports (geometric α (n+1))

theorem solution {σ : Simp (Vector α) (n+1)} (h : Adapted σ)
    {c : Chain (Delta (n+1)) n} (hc : Closed _ n c)
    (hf : mapping σ n c ∈ supports (geometric α n)) :
    ∃ b, Solution σ c b := by
  let d := coning (Chains.center (n+1)) n c
  have he : boundary _ n (mapping σ (n+1) d) = mapping σ n c := by
    rw [boundary_mapping,show boundary _ n d = c from cone_fill _ hc]
  have hh (j) (u : Chain (Delta (n+1)) j) : mapping σ j u ∈ supports (within (range σ) j) :=
    mapping_within _ (fun x => mem_range_self x) u
  obtain ⟨b,hb,hb'⟩ := ambient_fill h.std h.domain (supports_inter hf (hh _ c)) (hh _ d) he
  obtain ⟨w,hw⟩ := Stokes.lift_chain (σ.continuous.isClosedEmbedding h.injective).isEmbedding
    (supports_mono inter_subset_right hb)
  refine ⟨w,map_injective σ h.injective n ?_,?_⟩
  · rw [← boundary_mapping,hw,hb']
  · rw [hw]
    exact supports_mono inter_subset_left hb

def pick (σ : Simp (Vector α) (n+1)) (c : Chain (Delta (n+1)) n) :=
  if h : ∃ b, Solution σ c b then h.choose else 0

theorem pick_eq {σ : Simp (Vector α) (n+1)} (h : Adapted σ)
    {c : Chain (Delta (n+1)) n} (hc : Closed _ n c)
    (hf : mapping σ n c ∈ supports (geometric α n)) :
    Solution σ c (pick σ c) := by
  have he := solution h hc hf
  rw [pick,dite_eq_left he]
  exact he.choose_spec

def replace : ∀ n, Simp (Vector α) n → Chain (Delta n) n
  | 0, _ => fundamental 0
  | n+1, σ => pick σ (assemble (fun i => replace n (face σ i)))

def side (σ : Simp (Vector α) (n+1)) := assemble (fun i => replace n (face σ i))

def rectify (α : Type) [Fintype α] (n : ℕ) : Chain (Vector α) n →ₗ[ℂ] Chain (Vector α) n :=
  extend (fun σ => mapping σ n (replace n σ))

theorem rectify_atom (σ : Simp (Vector α) n) : rectify α n (atom σ) = mapping σ n (replace n σ) :=
  extend_atom _ _

theorem rectify_zero (α : Type) [Fintype α] : rectify α 0 = LinearMap.id :=
  ext_atoms (fun _ => by simp [rectify_atom,replace,fundamental])

theorem mapping_side (σ : Simp (Vector α) (n+1)) :
    mapping σ n (side σ) = rectify α n (boundary _ n (atom σ)) := by
  simp only [side,assemble,boundary_atom,map_sum,map_smul,rectify_atom,face,mapping_comp]

def Oriented : ∀ n, Simp (Vector α) n → Prop
  | 0, _ => True
  | n+1, σ => boundary _ n (replace (n+1) σ) = side σ

theorem Oriented.boundary {σ : Simp (Vector α) (n+1)} (h : Oriented _ σ) :
    boundary _ n (rectify α (n+1) (atom σ)) = rectify α n (boundary _ n (atom σ)) := by
  rw [rectify_atom,boundary_mapping,show Chains.boundary _ n _ = _ from h,mapping_side]

end SharpPeriods.Filling
