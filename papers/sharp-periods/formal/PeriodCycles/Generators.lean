module

public import PeriodCycles.Free

@[expose] public section

/-!
# Singular chains as finite sums of continuous simplices

The generators and their coefficients are those of
Mathlib's singular simplicial set. The encoding is a
linear isomorphism in every degree.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Limits Opposite Convexity
open scoped Simplicial

namespace Chains

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))

abbrev Simp (X : Type) [TopologicalSpace X] (n : ℕ) := C(Delta n,X)

abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := Free (Simp X n)

abbrev ss (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)

abbrev cx (X : Type) [TopologicalSpace X] := (ss X).chainComplex Scalars

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

def simplexEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    (ss X).obj (op ⦋n⦌) ≃ Simp X n :=
  TopCat.toSSetObjEquiv _ _

def inclusion (σ : Simp X n) : Scalars ⟶ (cx X).X n :=
  (ss X).ιChainComplex ((simplexEquiv X n).symm σ)

def encode (X : Type) [TopologicalSpace X] (n : ℕ) : Chain X n →ₗ[ℂ] (cx X).X n :=
  extend (fun σ => inclusion σ (1 : ℂ))

@[simp] theorem encode_atom (σ : Simp X n) : encode X n (atom σ) = inclusion σ (1 : ℂ) :=
  extend_atom _ _

def decode (X : Type) [TopologicalSpace X] (n : ℕ) : (cx X).X n ⟶ ModuleCat.of ℂ (Chain X n) :=
  Sigma.desc (fun i => ModuleCat.ofHom (Finsupp.lsingle (simplexEquiv X n i)))

theorem inclusion_decode (σ : Simp X n) :
    inclusion σ ≫ decode X n = ModuleCat.ofHom (Finsupp.lsingle σ) := by
  unfold inclusion decode SSet.ιChainComplex
  rw [Sigma.ι_comp_desc,Equiv.apply_symm_apply]

theorem decode_encode (c : Chain X n) : decode X n (encode X n c) = c := by
  have h : (decode X n).hom.comp (encode X n) = LinearMap.id := by
    refine ext_atoms fun σ => ?_
    rw [LinearMap.comp_apply,encode_atom]
    exact ConcreteCategory.congr_hom (inclusion_decode σ) (1 : ℂ)
  exact LinearMap.congr_fun h c

theorem encode_decode (c : (cx X).X n) : encode X n (decode X n c) = c := by
  have h : decode X n ≫ ModuleCat.ofHom (encode X n) = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun i => ?_
    obtain ⟨σ,rfl⟩ := (simplexEquiv X n).symm.surjective i
    change inclusion σ ≫ decode X n ≫ _ = inclusion σ ≫ _
    rw [← Category.assoc,inclusion_decode,Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change encode X n (Finsupp.single σ z) = (inclusion σ).hom z
    rw [← Finsupp.smul_single_one,map_smul,show Finsupp.single σ 1 = atom σ from rfl,encode_atom]
    exact (map_smul (inclusion σ).hom z 1).symm.trans (by simp)
  exact ConcreteCategory.congr_hom h c

theorem encode_bijective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (encode X n) :=
  ⟨Function.LeftInverse.injective decode_encode,Function.RightInverse.surjective encode_decode⟩

def mapping (f : C(X,Y)) (n : ℕ) : Chain X n →ₗ[ℂ] Chain Y n := push (fun σ => f.comp σ)

@[simp] theorem mapping_atom (f : C(X,Y)) (σ : Simp X n) :
    mapping f n (atom σ) = atom (f.comp σ) := push_atom _ _

theorem encode_map (f : C(X,Y)) (c : Chain X n) :
    encode Y n (mapping f n c) = (absolute.map (TopCat.ofHom f)).f n (encode X n c) := by
  have h : (encode Y n).comp (mapping f n) =
      ((absolute.map (TopCat.ofHom f)).f n).hom.comp (encode X n) := by
    refine ext_atoms fun σ => ?_
    change encode Y n (mapping f n (atom σ)) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Scalars).f n (encode X n (atom σ))
    simp only [mapping_atom,encode_atom]
    exact (ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (ss X) (ss Y) (R := Scalars)
      (TopCat.toSSet.map (TopCat.ofHom f)) ((simplexEquiv X n).symm σ)) (1 : ℂ)).symm
  exact LinearMap.congr_fun h c

end Chains

end SharpPeriods.Cycles
