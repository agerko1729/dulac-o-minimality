module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import PeriodGeometry.AlgebraicDerivative

@[expose] public section

/-!
# Nonvanishing specializations at all sufficiently large primes
-/

namespace SharpPeriods.Split

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Specialization through an affine map over a principal open
-/

section BasicOpen

open PrimeSpectrum

variable {R S : Type} [CommRing R] [CommRing S]

/-- A constructible set containing the zero ideal contains a nonempty
principal open. -/
theorem generic_open {A : Set (PrimeSpectrum R)} (h : Topology.IsConstructible A)
    (x : PrimeSpectrum R) (hx : x.asIdeal = ⊥) (ha : x ∈ A) :
    ∃ b : R, b ≠ 0 ∧ (basicOpen b : Set (PrimeSpectrum R)) ⊆ A := by
  obtain ⟨s,rfl⟩ := exists_constructibleSetData_iff.mpr h
  obtain ⟨t,ht,hx',hx''⟩ := mem_iUnion₂.mp ha
  have h₀ : ∀ i, t.g i = 0 := by
    intro i
    have he := hx' (mem_range_self i)
    rw [hx] at he
    exact he
  refine ⟨t.f,fun he => hx'' (singleton_subset_iff.mpr ?_),fun y hy => mem_iUnion₂.mpr ⟨t,ht,?_,?_⟩⟩
  · rw [he]; exact x.asIdeal.zero_mem
  · exact range_subset_iff.mpr fun i => by rw [h₀]; exact y.asIdeal.zero_mem
  · exact fun he => hy (singleton_subset_iff.mp he)

theorem covers [IsDomain S] (f : R →+* S) (hf : Function.Injective f) (hp : f.FinitePresentation)
    {z : S} (hz : z ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ (basicOpen a : Set (PrimeSpectrum R)) ⊆ comap f '' basicOpen z := by
  let x : PrimeSpectrum S := ⟨⊥,inferInstance⟩
  have he : (comap f x).asIdeal = ⊥ := Ideal.comap_bot_of_injective f hf
  exact generic_open (isConstructible_comap_image hp isConstructible_basicOpen)
    (comap f x) he ⟨x,hz,rfl⟩

/-- The field may change, but the kernel on the base is preserved. -/
theorem lift_specializations [IsDomain S] (f : R →+* S) (hf : Function.Injective f) (hp : f.FinitePresentation)
    {z : S} (hz : z ≠ 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ (F : Type) [Field F] (g : R →+* F), g a ≠ 0 →
      ∃ (E : Type) (_ : Field E) (h : S →+* E), h z ≠ 0 ∧ ∀ b, h (f b) = 0 ↔ g b = 0 := by
  obtain ⟨a,ha,h⟩ := covers f hf hp hz
  refine ⟨a,ha,fun F _ g hg => ?_⟩
  let x : PrimeSpectrum R := ⟨RingHom.ker g,RingHom.ker_isPrime g⟩
  obtain ⟨y,hy,he⟩ := h (show x ∈ basicOpen a from hg)
  let Q := S ⧸ y.asIdeal
  let E := FractionRing Q
  let u := (algebraMap Q E).comp (Ideal.Quotient.mk y.asIdeal)
  have hu (b) : u b = 0 ↔ b ∈ y.asIdeal := by
    change algebraMap Q E (Ideal.Quotient.mk y.asIdeal b) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨E,inferInstance,u,(hu z).not.mpr hy,fun b => ?_⟩
  rw [hu]
  change b ∈ (comap f y).asIdeal ↔ b ∈ x.asIdeal
  rw [he]

end BasicOpen

/-!
## Nonvanishing specializations at all sufficiently large primes
-/

section ArbitraryPrime

open Arithmetic

variable {K : Type} [Field K] [CharZero K] {B : Subring K}

omit [CharZero K] in
theorem finite_pres {R : Type} [CommRing R] [IsNoetherianRing R] (f : R →+* B)
    (hg : Generated B) : f.FinitePresentation := by
  let _ := f.toAlgebra
  let _ := hg.finiteType
  have ht : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType ℤ R B
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp ht)

theorem mod_nonzero {a : ℤ} (ha : a ≠ 0) {p : ℕ} (h : a.natAbs < p) : (a : ZMod p) ≠ 0 := by
  intro he
  have hd : (p:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr hd)
  exact h.not_ge hl

/-- Nonzero elements survive specialization at every sufficiently
large prime. No upper bound on the residual field is needed. -/
theorem specialize (hg : Generated B) {z : B} (hz : z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ (F : Type) (_ : Field F) (g : B →+* F), (p:F)=0 ∧ g z ≠ 0 := by
  let f := Int.castRingHom B
  obtain ⟨a,ha,h⟩ := lift_specializations f Int.cast_injective (finite_pres f hg) hz
  filter_upwards [eventually_gt_atTop a.natAbs] with p hp hp'
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨F,hF,g,hz',hmap⟩ := h (ZMod p) (Int.castRingHom _) (mod_nonzero ha hp)
  refine ⟨F,hF,g,?_,hz'⟩
  simpa only [map_natCast] using (hmap p).mpr (by simp)

theorem specialize_large (hg : Generated B) {z : B} (hz : z ≠ 0) (N : ℕ) :
    ∃ p ≥ N, p.Prime ∧ ∃ (F : Type) (_ : Field F) (g : B →+* F), (p:F)=0 ∧ g z ≠ 0 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (specialize hg hz)
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+M)
  exact ⟨p,by omega,hq,hM p (by omega) hq⟩

end ArbitraryPrime

end
end SharpPeriods.Split
