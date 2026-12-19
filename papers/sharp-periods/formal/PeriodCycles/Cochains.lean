module

public import PeriodCycles.Kernel
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Pairings and finite Stokes tests

A finite set of identities on the model simplices
suffices for a cochain to descend uniquely to actual
relative singular homology. In degree zero no boundary
term is used.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags

namespace Chains

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Full boundary, taken to be zero in degree zero. -/
def fullBoundary (X : Type) [TopologicalSpace X] : ∀ n, Chain X n →ₗ[ℂ] Chain X n.pred
  | 0 => 0
  | k+1 => boundary X k

theorem fullBoundary_boundary (c : Chain X (n+1)) : fullBoundary X n (boundary X n c) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact boundary_squared c

theorem IsCycle.full {A : Set X} {c : Chain X n} (h : IsCycle A n c) :
    fullBoundary X n c ∈ supports (within A n.pred) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact h

def pairing (f : Simp X n → ℂ) (g : Simp X n.pred → ℂ) : Chain X n →ₗ[ℂ] ℂ :=
  extend f - (extend g).comp (fullBoundary X n)

variable {V : Type} [Fintype V] {A Z : Set (Vector V)}

theorem full_pieces {c : Chain A n} (h : c ∈ supports (pieces A n)) :
    fullBoundary A n c ∈ supports (pieces A n.pred) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n => exact pieces_boundary h

/-- Closedness of the top integrals and the primitive
identity on relative simplices. -/
structure Stokes (A Z : Set (Vector V)) (n : ℕ) (f : Simp A n → ℂ) (g : Simp A n.pred → ℂ) : Prop where
  closed : ∀ σ ∈ pieces A (n+1), extend f (boundary A n (atom σ)) = 0
  relative : ∀ σ ∈ pieces A n, σ ∈ within (part A Z) n → f σ = extend g (fullBoundary A n (atom σ))

variable {f : Simp A n → ℂ} {g : Simp A n.pred → ℂ}

theorem Stokes.vanish (h : Stokes A Z n f g) (hA : A ⊆ std V) (ha : Downward A) (hz : Downward Z)
    {c : Chain A n} (hc : c ∈ supports (pieces A n)) (he : residue (part A Z) n c = 0) :
    pairing f g c = 0 := by
  obtain ⟨u,hu,hr⟩ := (finite_kernel hA ha hz hc).mp he
  have hh : pairing f g (boundary A n u) = 0 := by
    have ht : extend f (boundary A n u) = 0 :=
      supported_ext (f := (extend f).comp (boundary A n)) (g := 0) h.closed hu
    simp only [pairing,LinearMap.sub_apply,LinearMap.comp_apply,fullBoundary_boundary,map_zero,ht,sub_self]
  have hs := supports_inter ((supports (pieces A n)).sub_mem hc (pieces_boundary hu)) hr
  have h' : pairing f g (c - boundary A n u) = 0 := by
    refine supported_ext (f := pairing f g) (g := 0) ?_ hs
    intro σ hσ
    simp only [pairing,LinearMap.sub_apply,LinearMap.comp_apply,extend_atom,
      h.relative σ hσ.1 hσ.2,sub_self,LinearMap.zero_apply]
  rwa [map_sub,hh,sub_zero] at h'

def Integrates (A Z : Set (Vector V)) (n : ℕ) (f : Simp A n → ℂ) (g : Simp A n.pred → ℂ)
    (L : H (part A Z) n →ₗ[ℂ] ℂ) : Prop :=
  ∀ c ∈ supports (pieces A n), ∀ v, Represents (part A Z) n c v → L v = pairing f g c

theorem Stokes.descend (h : Stokes A Z n f g) (hA : A ⊆ std V) (ha : Downward A) (hz : Downward Z) :
    ∃! L, Integrates A Z n f g L := by
  let F := classOf (part A Z) n (matrix (pieces A n))
  let R : simplicial A Z n →ₗ[ℂ] ℂ :=
    ((pairing f g).comp (matrix (pieces A n))).comp (simplicial A Z n).subtype
  have hF : Function.Surjective F := finite_comparison A Z hA ha hz n
  have hR : F.ker ≤ R.ker := by
    intro x hx
    have hr := represents_class (part A Z) n (matrix (pieces A n)) x
    have he : residue (part A Z) n (matrix (pieces A n) x.val) = 0 :=
      hr.trans ((congrArg (image _ _) hx).trans (map_zero _))
    exact h.vanish hA ha hz (matrix_supported _ x.val) he
  let L := F.liftOfSurjective hF ⟨R,hR⟩
  have hL (x : simplicial A Z n) : L (F x) = R x := by simp [L]
  refine ⟨L,?_,?_⟩
  · intro c hc v hv
    obtain ⟨x,rfl⟩ := hF v
    rw [hL]
    let y := matrix (pieces A n) x.val
    have he : residue (part A Z) n (y-c) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (represents_class _ _ _ x).trans hv.symm
    have hh := h.vanish hA ha hz ((supports (pieces A n)).sub_mem (matrix_supported _ _) hc) he
    rw [map_sub,sub_eq_zero] at hh
    exact hh
  · intro K hK
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := hF v
    rw [hL]
    exact hK _ (matrix_supported _ _) _ (represents_class _ _ _ x)

end Chains

end SharpPeriods.Cycles
