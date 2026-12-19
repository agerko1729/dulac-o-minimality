module

public import PeriodGeometry.DualRows
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

/-!
# Identification with the module double dual

If the module contains a scaled set of standard rows, every
linear functional is evaluation against a unique rational
column. Applying this twice identifies the hull of a cleared
module with its module double dual, carrying inclusion to
the natural evaluation map.
-/

noncomputable section

set_option autoImplicit false

open Set Matrix Module

namespace SharpPeriods.Lattice

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {r : ℕ} (M : Submodule R (Row K r))

def paired (y : dualRows R (M : Set (Row K r))) (x : M) : R := (y.property x.val x.property).choose

omit [IsDomain R] [IsFractionRing R K] in
theorem paired_eq (y : dualRows R (M : Set (Row K r))) (x : M) : algebraMap R K (paired M y x) = x.val ⬝ᵥ y.val :=
  (y.property x.val x.property).choose_spec

def evalColumn (y : dualRows R (M : Set (Row K r))) : Module.Dual R M where
  toFun := paired M y
  map_add' x z := by
    apply IsFractionRing.injective R K
    simp only [map_add,paired_eq,Submodule.coe_add,add_dotProduct]
  map_smul' a x := by
    apply IsFractionRing.injective R K
    simp only [smul_eq_mul,map_mul,paired_eq,Submodule.coe_smul,smul_dotProduct,RingHom.id_apply]
    rw [Algebra.smul_def]

def evaluate : dualRows R (M : Set (Row K r)) →ₗ[R] Module.Dual R M where
  toFun := evalColumn M
  map_add' y z := by
    ext x
    apply IsFractionRing.injective R K
    change algebraMap R K (paired M (y+z) x) = algebraMap R K (paired M y x + paired M z x)
    rw [map_add,paired_eq,paired_eq,paired_eq,Submodule.coe_add,dotProduct_add]
  map_smul' a y := by
    ext x
    apply IsFractionRing.injective R K
    change algebraMap R K (paired M (a • y) x) = algebraMap R K (a * paired M y x)
    rw [map_mul,paired_eq,paired_eq,Submodule.coe_smul,dotProduct_smul,Algebra.smul_def]

variable {M} {c : R}

def AtScale (M : Submodule R (Row K r)) (c : R) : Prop :=
  ∀ i, Pi.single i (algebraMap R K c) ∈ M

def generator (h : AtScale M c) (i : Fin r) : M := ⟨Pi.single i (algebraMap R K c),h i⟩

omit [IsDomain R] [IsFractionRing R K] in
theorem generator_pair (h : AtScale M c) (i : Fin r) (y : Row K r) :
    (generator h i).val ⬝ᵥ y = algebraMap R K c * y i := single_dotProduct ..

omit [IsDomain R] in
theorem evaluate_injective (hc : c ≠ 0) (h : AtScale M c) : Function.Injective (evaluate M) := by
  intro x y he
  apply Subtype.ext
  funext i
  apply mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc : algebraMap R K c ≠ 0)
  have hh := congrArg (fun f : Module.Dual R M => algebraMap R K (f (generator h i))) he
  change algebraMap R K (paired M x (generator h i)) = algebraMap R K (paired M y (generator h i)) at hh
  simpa only [paired_eq,generator_pair] using hh

/-- Each rational row becomes an integral combination of
the scaled standard rows after multiplication by a nonzero
element of the original domain. -/
theorem scaled_combination (hc : c ≠ 0) (h : AtScale M c) (x : M) :
    ∃ d : R, d ≠ 0 ∧ ∃ a : Fin r → R, d • x = ∑ i, a i • generator h i := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x.val
  choose a ha using hb
  refine ⟨b*c,mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp b.property) hc,a,Subtype.ext ?_⟩
  funext i
  simp only [Submodule.coe_smul,Submodule.coe_sum,Pi.smul_apply,Finset.sum_apply,generator]
  simp only [Algebra.smul_def,map_mul,Pi.single_apply,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  rw [ha,Algebra.smul_def,mul_right_comm]

theorem represents {c : R} (hc : c ≠ 0) (h : AtScale M c) (f : Module.Dual R M) :
    ∃ y : Row K r, ∀ x : M, algebraMap R K (f x) = x.val ⬝ᵥ y := by
  let y := fun i => algebraMap R K (f (generator h i)) / algebraMap R K c
  have hh (i) : algebraMap R K (f (generator h i)) = (generator h i).val ⬝ᵥ y := by
    rw [generator_pair]
    exact (mul_div_cancel₀ _ (IsFractionRing.to_map_eq_zero_iff.not.mpr hc)).symm
  refine ⟨y,fun x => ?_⟩
  obtain ⟨d,hd,a,he⟩ := scaled_combination hc h x
  have hg : algebraMap R K (f (d • x)) = (d • x : M).val ⬝ᵥ y := by
    rw [he,map_sum,map_sum,Submodule.coe_sum,sum_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,map_mul,hh,Submodule.coe_smul,smul_dotProduct,Algebra.smul_def]
  rw [map_smul,smul_eq_mul,map_mul,Submodule.coe_smul,smul_dotProduct,Algebra.smul_def] at hg
  exact mul_left_cancel₀ (IsFractionRing.to_map_eq_zero_iff.not.mpr hd) hg

theorem evaluate_surjective (hc : c ≠ 0) (h : AtScale M c) : Function.Surjective (evaluate M) := by
  intro f
  obtain ⟨y,hy⟩ := represents hc h f
  have he : y ∈ dualRows R (M : Set (Row K r)) := fun x hx => ⟨_,hy ⟨x,hx⟩⟩
  let z : dualRows R (M : Set (Row K r)) := ⟨y,he⟩
  refine ⟨z,?_⟩
  ext x
  exact IsFractionRing.injective R K ((paired_eq M z x).trans (hy x).symm)

def dualEquiv (hc : c ≠ 0) (h : AtScale M c) : dualRows R (M : Set (Row K r)) ≃ₗ[R] Module.Dual R M :=
  LinearEquiv.ofBijective (evaluate M) ⟨evaluate_injective hc h,evaluate_surjective hc h⟩

def hullEquiv {τ : R} (hτ : τ ≠ 0) (ht : M ≤ cleared R (algebraMap R K τ)) (hc : c ≠ 0)
    (h : AtScale M c) : hull R (M : Set (Row K r)) ≃ₗ[R] Module.Dual R (Module.Dual R M) :=
  (dualEquiv hτ (scaled_mem_dual ht)).trans (dualEquiv hc h).symm.dualMap

theorem hullEquiv_apply {τ : R} (hτ : τ ≠ 0) (ht : M ≤ cleared R (algebraMap R K τ)) (hc : c ≠ 0)
    (h : AtScale M c) (x : M) (f : Module.Dual R M) :
    hullEquiv hτ ht hc h ⟨x.val,hull_contains _ x.property⟩ f = f x := by
  let y := (dualEquiv hc h).symm f
  let u : hull R (M : Set (Row K r)) := ⟨x.val,hull_contains _ x.property⟩
  change paired (dualRows R (M : Set (Row K r))) u y = f x
  have he : paired M y x = f x :=
    congrArg (fun a : Module.Dual R M => a x) ((dualEquiv hc h).apply_symm_apply f)
  rw [← he]
  apply IsFractionRing.injective R K
  exact (paired_eq (dualRows R (M : Set (Row K r))) u y).trans
    ((dotProduct_comm y.val x.val).trans (paired_eq M y x).symm)

end SharpPeriods.Lattice