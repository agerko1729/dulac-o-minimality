module

public import SharpLN.Elimination
public import SharpLN.PolyLevels
import SharpLN.LevelMinima
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Number of realized sign conditions

The total number of distinct sign profiles is bounded by the
sum of the component counts of the active-test levels. This
argument does not enumerate all possible Boolean assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Delineation

open Set SmoothSA FiberDescent Filter
open scoped Topology

noncomputable section

variable {n D k : ℕ} {s : Finset (Pol n)} {x y : Space n}

theorem reg_eq (h : y ∈ region s x) : region s x = region s y :=
  Subset.antisymm (fun _ hh => reg_trans (reg_symm h) hh) (fun _ hh => reg_trans h hh)

theorem ListBound.region (h : ListBound s D) (x : Space n) :
    SignBudget id (region s x) D :=
  ⟨s, h.card, h.degree, fun _ _ hh =>
    ⟨fun h₁ => reg_trans h₁ hh, fun h₂ => reg_trans h₂ (reg_symm hh)⟩⟩

private theorem clopen (x : Space n) (k : ℕ) :
    IsClopen {z : testLevel s k | z.val ∈ region s x} := by
  have he (z : testLevel s k) : ∀ᶠ w in 𝓝 z, z.val ∈ region s x ↔ w.val ∈ region s x := by
    filter_upwards [signs_on_level s k z] with w hw
    exact ⟨fun h => reg_trans h hw, fun h => reg_trans h (reg_symm hw)⟩
  constructor
  · apply isOpen_compl_iff.mp
    exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun w hw => mt hw.mpr hz
  · exact isOpen_iff_mem_nhds.mpr fun z hz => (he z).mono fun w hw => hw.mp hz

theorem regions_on_level (h : ListBound s D) (k : ℕ) :
    (region s '' testLevel s k).encard ≤ ((2*D^2+3)^n : ℕ) := by
  let I := region s '' testLevel s k
  choose y hy he using fun i : I => i.prop
  let f (i : I) : testLevel s k := ⟨y i,hy i⟩
  have hi : Function.Injective (ConnectedComponents.mk ∘ f) := by
    intro a b hab
    have hconn := ConnectedComponents.coe_eq_coe'.mp hab
    have hm := (clopen (s := s) (y b) k).connectedComponent_subset
      (show f b ∈ {z : testLevel s k | z.val ∈ region s (y b)} from reg_refl _ _) hconn
    exact Subtype.ext ((he a).symm.trans ((reg_eq hm).symm.trans (he b)))
  apply (ENat.card_le_card_of_injective hi).trans
  rw [level_eq]
  exact Minima.level_bound _ _ (signDetector_degree h.card h.degree _)
    (signDetector_degree h.card h.degree _) (detector_nonneg _ _)

theorem region_count (h : ListBound s D) :
    (range (region s)).encard ≤ ((D+2)^componentExponent n : ℕ) := by
  let A (k : Fin (D+1)) := region s '' testLevel s k.val
  have hs : range (region s) ⊆ ⋃ k, A k := by
    rintro _ ⟨x,rfl⟩
    have hh : (activeTests s x).card ≤ D := (Finset.card_filter_le _ _).trans h.card
    exact mem_iUnion_of_mem (⟨_,Nat.lt_succ_of_le hh⟩ : Fin (D+1)) ⟨x,rfl,rfl⟩
  calc
    _ ≤ (⋃ k, A k).encard := encard_mono hs
    _ ≤ ∑ k, (A k).encard := by simpa using Finset.set_encard_biUnion_le Finset.univ A
    _ ≤ ∑ _k : Fin (D+1), (↑((2*D^2+3)^n : ℕ) : ℕ∞) :=
      Finset.sum_le_sum fun k _ => regions_on_level h k.val
    _ = (((D+1)*(2*D^2+3)^n : ℕ) : ℕ∞) := by simp
    _ ≤ _ := Nat.cast_le.mpr (level_cost _ _)

end
end SharpLN.Delineation
