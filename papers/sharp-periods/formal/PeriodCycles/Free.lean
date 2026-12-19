module

public import PeriodCycles.Equivalence
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

/-!
# Chains in free coordinates

Finite supports let us subdivide a whole chain a common
number of times. The comparison with the singular chain
complex will preserve the generators and the differential.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport

namespace Chains

open scoped Classical

variable {α β κ M : Type} [AddCommGroup M] [Module ℂ M]

abbrev Free (α : Type) := α →₀ ℂ

def atom (i : α) : Free α := Finsupp.single i 1

def extend (g : α → M) : Free α →ₗ[ℂ] M := Finsupp.linearCombination ℂ g

@[simp] theorem extend_atom (g : α → M) (i : α) : extend g (atom i) = g i := by
  simp [extend,atom]

theorem ext_atoms {f g : Free α →ₗ[ℂ] M} (h : ∀ i, f (atom i) = g (atom i)) : f = g := by
  refine Finsupp.lhom_ext (fun i c => ?_)
  rw [← Finsupp.smul_single_one,map_smul,map_smul]
  exact congrArg (c • ·) (h i)

def push (g : α → β) := Finsupp.lmapDomain ℂ ℂ g

@[simp] theorem push_atom (g : α → β) (i : α) : push g (atom i) = atom (g i) := by
  simp [push,atom]

theorem push_comp (f : α → β) (g : β → κ) : push (g ∘ f) = (push g).comp (push f) :=
  Finsupp.lmapDomain_comp ℂ ℂ _ _

theorem push_injective {g : α → β} (h : Function.Injective g) : Function.Injective (push g) :=
  Finsupp.mapDomain_injective h

abbrev supports (S : Set α) := Finsupp.supported ℂ ℂ S

theorem supported_atom {S : Set α} {x : α} (hx : x ∈ S) : atom x ∈ supports S :=
  Finsupp.single_mem_supported ℂ _ hx

theorem sum_atoms (x : Free α) : ∑ i ∈ x.support, x i • atom i = x := by
  simp only [atom,Finsupp.smul_single_one]
  exact x.sum_single

theorem apply_supported {S : Set α} {T : Submodule ℂ M} (f : Free α →ₗ[ℂ] M)
    (h : ∀ i ∈ S, f (atom i) ∈ T) {c : Free α} (hc : c ∈ supports S) : f c ∈ T := by
  rw [← sum_atoms c,map_sum]
  exact T.sum_mem (fun i hi => by rw [map_smul]; exact T.smul_mem _ (h i (hc hi)))

theorem supported_ext {f g : Free α →ₗ[ℂ] M} {S : Set α} (h : ∀ i ∈ S, f (atom i) = g (atom i))
    {c : Free α} (hc : c ∈ supports S) : f c = g c := by
  rw [← sum_atoms c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [map_smul,map_smul,h _ (hc hi)]

theorem supports_push {S : Set α} {T : Set β} {f : α → β} (h : MapsTo f S T)
    {c : Free α} (hc : c ∈ supports S) : push f c ∈ supports T :=
  apply_supported _ (fun _ hi => by rw [push_atom]; exact supported_atom (h hi)) hc

theorem push_range (g : α → β) : (push g).range = supports (range g) := by
  apply le_antisymm
  · rintro x ⟨c,rfl⟩
    exact supports_push (f := g) (S := univ) (T := range g) (fun i _ => ⟨i,rfl⟩) (fun _ _ => mem_univ _)
  · intro c hc
    apply apply_supported LinearMap.id (T := (push g).range) _ hc
    rintro x ⟨i,rfl⟩
    exact ⟨atom i,push_atom _ _⟩

end Chains

end SharpPeriods.Cycles
