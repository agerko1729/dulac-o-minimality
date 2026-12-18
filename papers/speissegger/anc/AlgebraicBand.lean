module

public import AlgebraicRank
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
open Set 
namespace Speissegger.AlgebraicSections
open Question
open FamilyQuestion (fibre Given Names)
set_option autoImplicit false

open Filter Topology
variable {S : Set ℝ}

def cuts (S : Set ℝ) := Sᶜ \ interior Sᶜ

def band (S : Set ℝ) (n : ℕ) := {x ∈ S | rank (cuts S) x = n}

theorem band_open (ho : IsOpen S) (n : ℕ) : IsOpen (band S n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,he⟩
  obtain ⟨u,v,h₁,h₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  have hm {y z} (hy : y ∈ Ioo u v) (hz : z ∈ Ioo u v) (hle : y ≤ z) :
      rank (cuts S) y = rank (cuts S) z :=
    rank_same hle fun _ h h' => h'.1 (h₂ ⟨hy.1.trans_le h.1,h.2.trans hz.2⟩)
  filter_upwards [isOpen_Ioo.mem_nhds h₁] with y hy
  refine ⟨h₂ hy,?_⟩
  rcases le_total y x with h | h
  · exact (hm hy h₁ h).trans he
  exact (hm h₁ hy h).symm.trans he

theorem band_interval (ho : IsOpen S) (hf : (cuts S).Finite) (n : ℕ) :
    (band S n).OrdConnected := by
  constructor
  rintro x ⟨hx,he⟩ y ⟨hy,he'⟩ z hz
  have hle := hz.1.trans hz.2
  have hm : Icc x y ⊆ S ∪ interior Sᶜ := by
    intro q hq
    by_cases h : q ∈ S
    · exact .inl h
    right
    by_contra hn
    have hl : q < y := lt_of_le_of_ne hq.2 (fun hh => h (hh.symm ▸ hy))
    exact (rank_cut hf ⟨h,hn⟩ hq.1 hl).ne (he.trans he'.symm)
  have hs : z ∈ S := by
    by_contra hn
    obtain ⟨w,_,hw,hw'⟩ := isPreconnected_Icc S (interior Sᶜ) ho isOpen_interior hm
      ⟨x,left_mem_Icc.mpr hle,hx⟩ ⟨z,hz,(hm hz).resolve_left hn⟩
    exact interior_subset hw' hw
  exact ⟨hs,le_antisymm ((rank_mono hf hz.2).trans_eq he') (he.symm.trans_le (rank_mono hf hz.1))⟩

end Speissegger.AlgebraicSections
