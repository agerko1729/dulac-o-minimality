module

public import PeriodGeometry.PullLattice
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

/-!
# Centers of discrete valuations on a projective cover

Choose a homogeneous coordinate with minimal valuation.
All ratios are then integral. On a finite principal
cover of this affine chart, a partition of unity
supplies at least one localizing denominator of valuation
zero. Only identities in the function field are needed.
-/

noncomputable section

set_option autoImplicit false

open Set IsLocalRing

namespace SharpPeriods.Lattice

variable {k K L R : Type*} [CommRing k] [Field K] [Field L] [CommRing R]
    [Algebra R L] [IsDomain R] [IsFractionRing R L]

def localRing (R : Type*) [CommRing R] [Algebra R L] (f : K →+* L) :=
  (algebraMap R L).range.comap f

theorem valued_coordinate [ValuationRing R] {m : ℕ} (x : Fin m → L) (hx : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, InRing R (x j / x i) := by
  classical
  have hh (s : Finset (Fin m)) : ∃ i, x i ≠ 0 ∧ ∀ j ∈ s, InRing R (x j / x i) := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨i,hi⟩ := hx; exact ⟨i,hi,by simp⟩
    | insert j s hj ih =>
      obtain ⟨i,hi,he⟩ := ih
      by_cases hn : x j = 0
      · refine ⟨i,hi,?_⟩
        rw [Finset.forall_mem_insert]
        exact ⟨by rw [hn,zero_div]; exact InRing.zero,he⟩
      rcases ValuationRing.isInteger_or_isInteger R (x j / x i) with h | h
      · exact ⟨i,hi,by rw [Finset.forall_mem_insert]; exact ⟨h,he⟩⟩
      rw [inv_div] at h
      refine ⟨j,hn,?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨?_,fun a ha => ?_⟩
      · rw [div_self hn]; exact ⟨1,map_one _⟩
      · rw [← div_mul_div_cancel₀ hi]
        exact (he a ha).mul h
  obtain ⟨i,hi,he⟩ := hh Finset.univ
  exact ⟨i,hi,fun j => he j (Finset.mem_univ _)⟩

variable (γ : k →+* K)

def ratios {m : ℕ} (x : Fin m → K) (i : Fin m) : Subring K :=
  Subring.closure (range γ ∪ range (fun j => x j / x i))

def principalOpen (S : Subring K) (a : K) := Subring.closure ((S : Set K) ∪ {a⁻¹})

/-- A finite cover by principal opens of each nonempty
coordinate chart. The open functions may absorb the
coefficients of a Bézout identity. -/
structure ProjectiveCover where
  size : ℕ
  homogeneous : Fin size → K
  nonzero : ∃ i, homogeneous i ≠ 0
  count : Fin size → ℕ
  member : (i : Fin size) → Fin (count i) → K
  regular : ∀ i, homogeneous i ≠ 0 → ∀ j, member i j ∈ ratios γ homogeneous i
  sum_one : ∀ i, homogeneous i ≠ 0 → ∑ j, member i j = 1

namespace ProjectiveCover

variable {γ} (C : ProjectiveCover γ)

def chart (i : Fin C.size) (j : Fin (C.count i)) := principalOpen (ratios γ C.homogeneous i) (C.member i j)

variable (f : K →+* L)

theorem center [IsDiscreteValuationRing R] (h : ∀ z, InRing R (f (γ z))) :
    ∃ i, C.homogeneous i ≠ 0 ∧ ∃ j, C.member i j ≠ 0 ∧ C.chart i j ≤ localRing R f := by
  let S := localRing R f
  let x := C.homogeneous
  obtain ⟨i,hi,hx⟩ := valued_coordinate (R := R) (fun i => f (x i))
    (C.nonzero.imp fun i hi => (map_ne_zero f).mpr hi)
  have hi' : x i ≠ 0 := (map_ne_zero f).mp hi
  have hS : ratios γ x i ≤ S := by
    apply Subring.closure_le.mpr
    rintro _ (⟨t,rfl⟩ | ⟨j,rfl⟩)
    · exact h t
    · change InRing R (f (x j / x i))
      rw [map_div₀]
      exact hx j
  have ht (j) : InRing R (f (C.member i j)) := hS (C.regular i hi' j)
  choose a ha using ht
  have he : ∑ j, a j = 1 := by
    apply IsFractionRing.injective R L
    simp only [map_sum,map_one,ha]
    rw [← map_sum,C.sum_one i hi',map_one]
  have hu : ∃ j, IsUnit (a j) := by
    by_contra! hn
    have hj (j) : a j ∈ maximalIdeal R := by rw [mem_maximalIdeal,mem_nonunits_iff]; exact hn j
    exact Ideal.IsPrime.ne_top' ((maximalIdeal R).eq_top_of_isUnit_mem
      (he ▸ (maximalIdeal R).sum_mem (fun j _ => hj j)) isUnit_one)
  obtain ⟨j,hj⟩ := hu
  have hn : f (C.member i j) ≠ 0 := by rw [← ha]; exact (hj.map (algebraMap R L)).ne_zero
  refine ⟨i,hi',j,(map_ne_zero f).mp hn,Subring.closure_le.mpr ?_⟩
  rintro _ (hv | rfl)
  · exact hS hv
  change InRing R (f (C.member i j)⁻¹)
  refine InRing.of_unit_mul hj ?_
  rw [map_inv₀,ha,inv_mul_cancel₀ hn]
  exact ⟨1,map_one _⟩

end ProjectiveCover

end SharpPeriods.Lattice