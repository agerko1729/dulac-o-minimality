module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

/-!
# Detecting poles in a normal Noetherian domain

For a fraction outside the domain take a maximal proper
denominator ideal above its own denominator ideal. This
ideal is prime. Normality forces its extension to the
local ring to be principal, so the obstruction to regularity
is visible at a discrete valuation ring.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing

namespace SharpPeriods.Lattice

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

def InRing (R : Type*) [CommRing R] [Algebra R K] (x : K) : Prop :=
  ∃ a : R, algebraMap R K a = x

namespace InRing

theorem zero : InRing R (0 : K) := ⟨0,map_zero _⟩

theorem add {x y : K} (hx : InRing R x) (hy : InRing R y) : InRing R (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,map_add ..⟩

theorem sub {x y : K} (hx : InRing R x) (hy : InRing R y) : InRing R (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,map_sub ..⟩

theorem mul {x y : K} (hx : InRing R x) (hy : InRing R y) : InRing R (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,map_mul ..⟩

theorem map (a : R) : InRing R (algebraMap R K a) := ⟨a,rfl⟩

theorem tower (T : Type*) [CommRing T] [Algebra R T] [Algebra T K] [IsScalarTower R T K]
    {x : K} (hx : InRing R x) : InRing T x := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨algebraMap R T a,(IsScalarTower.algebraMap_apply R T K a).symm⟩

end InRing

def denominator (R : Type*) [CommRing R] [Algebra R K] (x : K) : Ideal R where
  carrier := {a | InRing R (x * algebraMap R K a)}
  zero_mem' := by simp only [mem_ofPred_eq,map_zero,mul_zero]; exact InRing.zero
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq,map_add,mul_add]
    exact InRing.add ha hb
  smul_mem' := by
    intro a b hb
    simp only [mem_ofPred_eq,smul_eq_mul,map_mul]
    rw [mul_left_comm]
    exact (InRing.map _).mul hb

theorem denominator_ne_top {x : K} (hx : ¬ InRing R x) : denominator R x ≠ ⊤ := by
  intro he
  have h : (1 : R) ∈ denominator R x := by rw [he]; exact Submodule.mem_top
  change InRing R (x * algebraMap R K 1) at h
  rw [map_one,mul_one] at h
  exact hx h

variable [IsNoetherianRing R]

theorem maximal_denominator {x : K} (hx : ¬ InRing R x) :
    ∃ w : K, ¬ InRing R w ∧ denominator R x ≤ denominator R w ∧ (denominator R w).IsPrime := by
  classical
  let S := {I : Ideal R | denominator R x ≤ I ∧ ∃ w : K, ¬ InRing R w ∧ denominator R w = I}
  obtain ⟨I,⟨hl,w,hw,rfl⟩,hm⟩ := wellFounded_gt.has_min S ⟨denominator R x,le_rfl,x,hx,rfl⟩
  refine ⟨w,hw,hl,denominator_ne_top hw,?_⟩
  intro a b hab
  by_cases ha : a ∈ denominator R w
  · exact Or.inl ha
  right
  let y := w*algebraMap R K a
  have hh : denominator R w ≤ denominator R y := by
    intro t ht
    change InRing R (w * algebraMap R K a * algebraMap R K t)
    rw [mul_right_comm]
    exact InRing.mul ht (InRing.map a)
  have he : denominator R w = denominator R y :=
    eq_of_le_of_not_lt hh (hm _ ⟨hl.trans hh,y,ha,rfl⟩)
  rw [he]
  change InRing R (w * algebraMap R K a * algebraMap R K b)
  rw [mul_assoc,← map_mul]
  exact hab

variable [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K]

/-- A nonintegral multiplier cannot carry a nonzero finite
ideal into itself. -/
theorem denominator_exits {w : K} (hw : ¬ InRing R w) :
    ∃ a ∈ denominator R w, ∃ b ∉ denominator R w, w * algebraMap R K a = algebraMap R K b := by
  let M := Submodule.map (Algebra.linearMap R K) (denominator R w)
  have hn : M ≠ ⊥ := by
    obtain ⟨⟨b,a⟩,he⟩ := IsLocalization.surj (nonZeroDivisors R) w
    have ha : (a : R) ∈ denominator R w := ⟨b,he.symm⟩
    rw [Submodule.ne_bot_iff]
    exact ⟨_,⟨(a : R),ha,rfl⟩,IsFractionRing.to_map_eq_zero_iff.not.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp a.property)⟩
  have hf : M.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
  by_contra! h
  have he : ∀ y ∈ M, w*y ∈ M := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := (show InRing R (w * algebraMap R K a) from ha)
    have hi : b ∈ denominator R w := by by_contra ht; exact h a ha b ht hb.symm
    exact ⟨b,hi,hb⟩
  exact hw (IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_of_smul_mem_submodule M hn hf w he))


omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
theorem localization_denominator (p : Ideal R) [p.IsPrime] {x : FractionRing R}
    (hx : InRing (Localization.AtPrime p) x) : ¬ denominator R x ≤ p := by
  obtain ⟨y,hy⟩ := hx
  let T := Localization.AtPrime p
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl y
  intro h
  apply b.property
  apply h
  refine ⟨a,?_⟩
  rw [← hy,IsScalarTower.algebraMap_apply R T (FractionRing R) a,
    IsScalarTower.algebraMap_apply R T (FractionRing R) b,← map_mul,he]

theorem denominator_dvr {w : FractionRing R} (hw : ¬ InRing R w) (p : Ideal R) [p.IsPrime]
    (he : denominator R w = p) : IsDiscreteValuationRing (Localization.AtPrime p) := by
  let K := FractionRing R
  let T := Localization.AtPrime p
  obtain ⟨u,hu,v,hv,h⟩ := denominator_exits hw
  rw [he] at hu hv
  have hu' : u ≠ 0 := by
    intro e
    rw [e,map_zero,mul_zero] at h
    exact hv ((IsFractionRing.to_map_eq_zero_iff.mp h.symm).symm ▸ p.zero_mem)
  have hi : algebraMap R T u ∈ maximalIdeal T := (IsLocalization.AtPrime.to_map_mem_maximal_iff T p u).mpr hu
  have hn : maximalIdeal T ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨_,hi,fun ht => hu' (IsFractionRing.to_map_eq_zero_iff.mp (?_ : algebraMap R K u = 0))⟩
    rw [IsScalarTower.algebraMap_apply R T K,ht,map_zero]
  have hunit : IsUnit (algebraMap R T v) := (IsLocalization.AtPrime.isUnit_to_map_iff T p v).mpr hv
  obtain ⟨v',hv'⟩ := isUnit_iff_exists_inv.mp hunit
  have hp : maximalIdeal T = Ideal.span {algebraMap R T u} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr hi))
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p T,Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨b,hb⟩ : InRing R (w * algebraMap R K a) := (he.symm ▸ ha : a ∈ denominator R w)
    have hab : b*u = v*a := by
      apply IsFractionRing.injective R K
      rw [map_mul,map_mul,hb,← h,mul_right_comm]
    change algebraMap R T a ∈ Ideal.span {algebraMap R T u}
    refine Ideal.mem_span_singleton'.mpr ⟨v'*algebraMap R T b,?_⟩
    rw [mul_assoc,← map_mul,hab,map_mul,← mul_assoc,mul_comm v',hv',one_mul]
  have hf : ¬ IsField T := isField_iff_maximalIdeal_eq.not.mpr hn
  have hm : (maximalIdeal T).IsPrincipal := ⟨⟨_,hp⟩⟩
  exact ((IsDiscreteValuationRing.TFAE T hf).out 1 5).mpr hm

/-- Test just the primes at which a pole can be detected.
The proof produces a height-one prime and proves that its
localization is a discrete valuation ring. -/
theorem regular_of_height_one {x : FractionRing R}
    (hx : ∀ (p : Ideal R) [p.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime p)],
      p.height = 1 → InRing (Localization.AtPrime p) x) : InRing R x := by
  by_contra h
  obtain ⟨w,hw,hl,hp⟩ := maximal_denominator h
  let p := denominator R w
  have : p.IsPrime := hp
  have : IsDiscreteValuationRing (Localization.AtPrime p) := denominator_dvr hw p rfl
  have hd := IsDiscreteValuationRing.ringKrullDim_eq_one (R := Localization.AtPrime p)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at hd
  have he : p.height = 1 := by exact_mod_cast hd
  exact localization_denominator p (hx p he) hl

end SharpPeriods.Lattice