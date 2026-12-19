module

public import PeriodCycles.Boundary
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# Representatives in relative singular homology

Project finite chains to the relative complex. Two
representatives of a class are compared in the cokernel
of the incoming differential. The next boundary lies
in the chain complex of the relative subset.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport HomologicalComplex

namespace Chains

variable {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)

abbrev relative := (singularPair (pair A)).chainComplex Scalars

abbrev project : cx X ⟶ relative A := (singularPair (pair A)).chainComplexπ Scalars

def rel : Chain X n →ₗ[ℂ] (relative A).X n := ((project A).f n).hom.comp (encode X n)

theorem rel_surjective : Function.Surjective (rel A n) :=
  ((ModuleCat.epi_iff_surjective (((singularPair (pair A)).chainComplexπ Scalars).f n)).mp
    inferInstance).comp (encode_bijective X n).2

theorem rel_eq_zero (c : Chain X n) : rel A n c = 0 ↔ c ∈ supports (within A n) := by
  let P := singularPair (pair A)
  have h := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (P.chainComplex_condition_f Scalars n))
    (P.isColimitCokernelCoforkChainComplexX Scalars n)
  have he : ((absolute.map (TopCat.ofHom (incl A))).f n).hom.range = ((project A).f n).hom.ker :=
    h.moduleCat_range_eq_ker
  change encode X n c ∈ ((project A).f n).hom.ker ↔ _
  rw [← he,← mapping_range]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := (encode_bijective A n).2 v
    exact ⟨w,(encode_bijective X n).1 ((encode_map (incl A) w).trans hv)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,(encode_map (incl A) v).symm⟩

theorem rel_boundary (c : Chain X (n+1)) :
    rel A n (boundary X n c) = (relative A).d (n+1) n (rel A (n+1) c) := by
  unfold rel
  simp only [LinearMap.comp_apply,encode_boundary]
  exact (ConcreteCategory.congr_hom ((project A).comm (n+1) n) _).symm

abbrev H := (singular n).obj (pair A)

def image : H A n →ₗ[ℂ] (relative A).opcycles n := ((relative A).homologyι n).hom

theorem image_injective : Function.Injective (image A n) :=
  (ModuleCat.mono_iff_injective ((relative A).homologyι n)).mp inferInstance

def residue : Chain X n →ₗ[ℂ] (relative A).opcycles n := ((relative A).pOpcycles n).hom.comp (rel A n)

theorem residue_surjective : Function.Surjective (residue A n) :=
  ((ModuleCat.epi_iff_surjective ((relative A).pOpcycles n)).mp inferInstance).comp (rel_surjective A n)

theorem residue_relative {c : Chain X n} (hc : c ∈ supports (within A n)) : residue A n c = 0 := by
  simp only [residue,LinearMap.comp_apply,(rel_eq_zero A n c).mpr hc,map_zero]

theorem residue_boundary (c : Chain X (n+1)) : residue A n (boundary X n c) = 0 := by
  rw [residue,LinearMap.comp_apply,rel_boundary]
  exact ConcreteCategory.congr_hom ((relative A).d_pOpcycles (n+1) n) _

def Represents (c : Chain X n) (v : H A n) : Prop := residue A n c = image A n v

theorem representative (v : H A n) : ∃ c, Represents A n c v := residue_surjective A n _

theorem boundary_relative {c : Chain X (n+1)} {v : H A (n+1)} (hc : Represents A (n+1) c v) :
    boundary X n c ∈ supports (within A n) := by
  apply (rel_eq_zero A n _).mp
  rw [rel_boundary]
  let K := relative A
  have he := ConcreteCategory.congr_hom (K.p_fromOpcycles (n+1) n) (rel A (n+1) c)
  have hz := ConcreteCategory.congr_hom (K.homologyι_comp_fromOpcycles (n+1) n) v
  exact he.symm.trans ((congrArg (K.fromOpcycles (n+1) n) hc).trans hz)

/-- Restrict any linear combination map to the subspace
representing relative cycles. -/
def cycles {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] Chain X n) :=
  (image A n).range.comap ((residue A n).comp f)

def classOf {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] Chain X n) :
    cycles A n f →ₗ[ℂ] H A n :=
  (LinearEquiv.ofInjective _ (image_injective A n)).symm.toLinearMap.comp
    (LinearMap.codRestrict _ (((residue A n).comp f).domRestrict (cycles A n f)) (fun x => x.2))

theorem represents_class {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] Chain X n)
    (x : cycles A n f) : Represents A n (f x) (classOf A n f x) := by
  let e := LinearEquiv.ofInjective _ (image_injective A n)
  let y : (image A n).range := ⟨_,x.2⟩
  exact (congrArg Subtype.val (e.apply_symm_apply y)).symm

theorem class_surjective {M : Type} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] Chain X n)
    (h : ∀ v : H A n, ∃ x, Represents A n (f x) v) : Function.Surjective (classOf A n f) := by
  intro v
  obtain ⟨x,hx⟩ := h v
  let y : cycles A n f := ⟨x,v,hx.symm⟩
  exact ⟨y,image_injective A n ((represents_class A n f y).symm.trans hx)⟩

end Chains

end SharpPeriods.Cycles
