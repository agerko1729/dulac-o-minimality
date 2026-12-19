module

public import PeriodCycles.Generators

@[expose] public section

/-!
# The oriented singular differential

The alternating face sum in free coordinates is the
singular differential. Thus the boundary of a boundary
vanishes, including in the presence of degeneracies.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Convexity
open scoped Simplicial

namespace Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def front (i : Fin (n+2)) : C(Delta n,Delta (n+1)) :=
  ⟨fun x => x.map i.succAbove,StdSimplex.continuous_map ℝ _⟩

def face (σ : Simp X (n+1)) (i : Fin (n+2)) := σ.comp (front i)

def sign {k : ℕ} (i : Fin k) : ℂ := (-1)^i.val

def boundary (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X (n+1) →ₗ[ℂ] Chain X n :=
  extend (fun σ => ∑ i, sign i • atom (face σ i))

@[simp] theorem boundary_atom (σ : Simp X (n+1)) :
    boundary X n (atom σ) = ∑ i, sign i • atom (face σ i) := extend_atom _ _

theorem encode_face (σ : Simp X (n+1)) (i : Fin (n+2)) :
    (ss X).δ i ((simplexEquiv X (n+1)).symm σ) = (simplexEquiv X n).symm (face σ i) := rfl

theorem encode_boundary (c : Chain X (n+1)) :
    encode X n (boundary X n c) = (cx X).d (n+1) n (encode X (n+1) c) := by
  have h : (encode X n).comp (boundary X n) = ((cx X).d (n+1) n).hom.comp (encode X (n+1)) := by
    refine ext_atoms fun σ => ?_
    simp only [LinearMap.comp_apply,boundary_atom,map_sum,map_smul,encode_atom]
    have hh := (ss X).ιChainComplex_d (R := Scalars) ((simplexEquiv X (n+1)).symm σ)
    simp only [encode_face] at hh
    have he := congrArg (fun k : Scalars ⟶ (cx X).X n => k.hom (1 : ℂ)) hh.symm
    simp only [ModuleCat.hom_sum,ModuleCat.hom_zsmul,ModuleCat.hom_comp,LinearMap.comp_apply,
      LinearMap.sum_apply,LinearMap.smul_apply] at he
    simpa only [inclusion,sign,← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one] using he
  exact LinearMap.congr_fun h c

@[simp] theorem boundary_squared (c : Chain X (n+2)) : boundary X n (boundary X (n+1) c) = 0 := by
  apply (encode_bijective X n).1
  rw [encode_boundary,encode_boundary,map_zero]
  exact ConcreteCategory.congr_hom ((cx X).d_comp_d (n+2) (n+1) n) _

theorem mapping_comp {Z : Type} [TopologicalSpace Z] (g : C(Y,Z)) (f : C(X,Y)) (c : Chain X n) :
    mapping (g.comp f) n c = mapping g n (mapping f n c) := by
  have h : mapping (g.comp f) n = (mapping g n).comp (mapping f n) := by
    refine ext_atoms fun σ => ?_
    simp [ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h c

theorem boundary_mapping (f : C(X,Y)) (c : Chain X (n+1)) :
    boundary Y n (mapping f (n+1) c) = mapping f n (boundary X n c) := by
  have h : (boundary Y n).comp (mapping f (n+1)) = (mapping f n).comp (boundary X n) := by
    refine ext_atoms fun σ => ?_
    simp [face,ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h c

def within (A : Set X) (n : ℕ) : Set (Simp X n) := {σ | ∀ x, σ x ∈ A}

def incl (A : Set X) : C(↥A,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem within_range (A : Set X) (n : ℕ) :
    within A n = range (fun σ : Simp A n => (incl A).comp σ) := by
  ext σ
  exact ⟨fun h => ⟨⟨fun x => ⟨σ x,h x⟩,σ.continuous.subtype_mk _⟩,rfl⟩,
    fun ⟨τ,h⟩ => h ▸ fun x => (τ x).property⟩

theorem mapping_range (A : Set X) (n : ℕ) :
    (mapping (incl A) n).range = supports (within A n) := by
  rw [mapping,push_range,within_range]

theorem map_injective (f : C(X,Y)) (h : Function.Injective f) (n : ℕ) :
    Function.Injective (mapping f n) := by
  apply push_injective
  intro σ τ he
  ext x
  exact h (DFunLike.congr_fun he x)

end Chains

end SharpPeriods.Cycles
