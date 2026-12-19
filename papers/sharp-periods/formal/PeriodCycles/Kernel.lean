module

public import PeriodCycles.Hull
public import PeriodCycles.Finite
public import PeriodCycles.Criterion

@[expose] public section

/-!
# Finite simplicial and singular boundaries agree

Subdivide a singular filling and its relative remainder
a common number of times. Round both to vertex chains,
and correct the original geometric chain within its
own faces. This gives a finite relative filling.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cycles

open CategoryTheory Set Transport Transport.Flags Filter

namespace Chains

open scoped Classical

variable {V : Type} [Fintype V] {n : ℕ} {A Z : Set (Vector V)}

theorem map_finite {c : Chain A n} (h : c ∈ supports (pieces A n)) :
    mapping (incl A) n c ∈ supports (finiteIn A n) := by
  refine supports_push ?_ h
  exact fun σ hσ => ⟨hσ,fun x => (σ x).property⟩

omit [Fintype V] in
theorem map_relative {c : Chain A n} (h : c ∈ supports (within (part A Z) n)) :
    mapping (incl A) n c ∈ supports (within Z n) := by
  refine supports_push ?_ h
  exact fun _ hσ => hσ

theorem lift_finite {c : Chain (Vector V) n} (h : c ∈ supports (finiteIn A n)) :
    ∃ u ∈ supports (pieces A n), mapping (incl A) n u = c := by
  have hu : c ∈ (mapping (incl A) n).range := by
    rw [mapping_range]
    exact supports_mono inter_subset_right h
  obtain ⟨u,rfl⟩ := hu
  exact ⟨u,reflect_mapping (f := incl A) Subtype.val_injective (supports_mono inter_subset_left h),rfl⟩

theorem eventually_admissible (hA : A ⊆ std V) (c : Chain A n) :
    ∀ᶠ k in atTop, repeated (Vector V) n k (mapping (incl A) n c) ∈ supports (admissible V n) := by
  let R : Set (↥A × ↥A) := Prod.map Subtype.val Subtype.val ⁻¹' near V
  have ho : IsOpen R := (near_open V).preimage (continuous_subtype_val.prodMap continuous_subtype_val)
  filter_upwards [small_chain ho (fun x => near_self (hA x.2)) c] with k hk
  rw [repeated_natural]
  refine supports_push ?_ hk
  exact fun σ hσ => ⟨fun x => hA (σ x).property,hσ⟩

theorem eventually_finite (hA : A ⊆ std V) (hz : Downward Z) {c : Chain A n}
    (h : mapping (incl A) n c ∈ supports (within Z n)) :
    ∀ᶠ k in atTop, approximate rounded k n (mapping (incl A) n c) ∈ supports (finiteIn Z n) :=
  (eventually_admissible hA c).mono fun k hk => straightening_mem hz hk (repeated_within k h)

theorem edge_relative (hz : Downward Z) {c : Chain A n} (hf : c ∈ supports (pieces A n))
    (hc : IsCycle (part A Z) n c) (k : ℕ) :
    edge rounded k n (mapping (incl A) n c) ∈ supports (finiteIn Z n) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ n =>
    rw [edge_succ,boundary_mapping]
    apply correction_finite k hz
    exact supports_inter (supports_mono inter_subset_left (map_finite (pieces_boundary hf))) (map_relative hc)

/-- The finite subcomplex of ordered vertex tuples
computes the kernel as well as the image on homology. -/
theorem finite_kernel (hA : A ⊆ std V) (ha : Downward A) (hz : Downward Z)
    {c : Chain A n} (hf : c ∈ supports (pieces A n)) :
    residue (part A Z) n c = 0 ↔ ∃ b ∈ supports (pieces A (n+1)),
      c - boundary A n b ∈ supports (within (part A Z) n) := by
  constructor
  · intro he
    have hr : Represents (part A Z) n c 0 := he.trans (map_zero _).symm
    obtain ⟨b,hb⟩ := (residue_eq_zero_iff c).mp he
    let x := mapping (incl A) n c
    let y := mapping (incl A) (n+1) b
    have hy : y ∈ supports (within A (n+1)) := mapping_within (incl A) (fun t => t.2) b
    obtain ⟨k,hy',hw⟩ := ((eventually_finite hA ha hy).and (eventually_finite hA hz (map_relative hb))).exists
    let v := approximate rounded k (n+1) y + correction rounded k n x
    have hv : v ∈ supports (finiteIn A (n+1)) :=
      Submodule.add_mem _ hy' (correction_finite k ha (map_finite hf))
    obtain ⟨u,hu,hu'⟩ := lift_finite hv
    have hd : mapping (incl A) n (c - boundary A n u) =
        approximate rounded k n (mapping (incl A) n (c - boundary A n b)) + edge rounded k n x := by
      rw [map_sub,← boundary_mapping,hu',map_sub,← boundary_mapping]
      change x - boundary _ n v = approximate rounded k n (x - boundary _ n y) + _
      unfold v
      rw [map_add,approximate_boundary,boundary_correction,map_sub]
      abel
    have hs : mapping (incl A) n (c - boundary A n u) ∈ supports (finiteIn Z n) := by
      rw [hd]
      exact Submodule.add_mem _ hw (edge_relative hz hf hr.isCycle k)
    exact ⟨u,hu,reflect_mapping (f := incl A) Subtype.val_injective (supports_mono inter_subset_right hs)⟩
  · rintro ⟨b,_,hb⟩
    exact (residue_eq_zero_iff c).mpr ⟨b,hb⟩

/-- Finite relative cycles modulo finite relative
boundaries agree with relative singular homology. -/
def ComparisonClaims : Prop :=
  ∀ (V : Type) (_ : Fintype V) (A Z : Set (Vector V)), A ⊆ std V → Downward A → Downward Z →
    ∀ n, Fintype.card (pieces A n) ≤ (Fintype.card V)^(n+1) ∧
      Function.Surjective (classOf (part A Z) n (matrix (pieces A n))) ∧
      ∀ c ∈ supports (pieces A n),
        ((∃ v, Represents (part A Z) n c v) ↔ IsCycle (part A Z) n c) ∧
        (residue (part A Z) n c = 0 ↔ ∃ b ∈ supports (pieces A (n+1)),
          c - boundary A n b ∈ supports (within (part A Z) n))

theorem comparison_verified : ComparisonClaims :=
  fun _ _ A Z hA ha hz n => ⟨card_pieces A n,finite_comparison A Z hA ha hz n,
    fun _ hc => ⟨⟨fun ⟨_,h⟩ => h.isCycle,fun h => h.represents⟩,finite_kernel hA ha hz hc⟩⟩

end Chains

end SharpPeriods.Cycles
