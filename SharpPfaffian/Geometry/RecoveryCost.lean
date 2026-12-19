module

public import SharpPfaffian.Geometry.RecoveryTopology
public import SharpPfaffian.Geometry.Scalar
import all SharpLN.VerticalCells

@[expose] public section

/-!
# Cost of continuous graph recovery

Take the relative closure of the union of selected cells.
No description of the subset of indices is needed. Its
size is bounded by the total number of partition cells.
-/

namespace SharpLN.Triangular

open LN Presentation Filtration Extension Set

set_option autoImplicit false

noncomputable section

variable {n m F D : ℕ} {G : Set (RealSpace n)} {Y : Set (RealSpace (n+1))}
  {f : RealSpace n → ℝ} {A : Assignment} {e u : ℕ → ℕ}

theorem recover_cells (P : Partition (fun _ : Fin 1 => Y) m) (ho : IsOpen G)
    (hf : ContinuousOn f G) (hs : sectionGraph G f ⊆ Y) (hb : Y ⊆ Fin.init ⁻¹' G) (hd : Dense Yᶜ) :
    ∃ s : Finset (Fin m), sectionGraph G f = closure (⋃ i ∈ s, P.part i) ∩ Fin.init ⁻¹' G := by
  classical
  let s := Finset.univ.filter fun i => P.part i ⊆ sectionGraph G f
  have hi : (⋃ i ∈ s, P.part i) ⊆ sectionGraph G f :=
    iUnion₂_subset fun _ hj => (Finset.mem_filter.mp hj).2
  refine ⟨s,Subset.antisymm ?_ ?_⟩
  · intro z hz
    let t (x : RealSpace n) : RealSpace (n+1) := Fin.snoc x (f x)
    have ht : ContinuousOn t G := snoc_continuousOn hf
    have he : t (Fin.init z) = z := by unfold t; rw [← hz.2,Fin.snoc_init_self]
    refine ⟨mem_closure_iff.mpr fun U hu hz' => ?_,hz.1⟩
    have hu' : IsOpen (G ∩ t ⁻¹' U) := ht.isOpen_inter_preimage ho hu
    have hx : Fin.init z ∈ G ∩ t ⁻¹' U := ⟨hz.1,show t (Fin.init z) ∈ U from he.symm ▸ hz'⟩
    obtain ⟨x,⟨hx,hx'⟩,hop⟩ := (open_base_dense P).inter_open_nonempty _ hu' ⟨_,hx⟩
    obtain ⟨i,hi⟩ := P.covers (t x)
    have hb' : x ∈ Fin.init '' P.part i := ⟨t x,hi,Fin.init_snoc _ _⟩
    have hm := whole_section P hf hs hb hd i (hop i hb') ⟨t x,hi,by simp [t,sectionGraph,hx]⟩
    exact ⟨t x,hx',mem_iUnion₂_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩) hi⟩
  · rw [← section_closure hf]
    exact inter_subset_inter_left _ (closure_mono hi)

def recoveryExponent (e : ℕ → ℕ) := padded (fun F => 3*e F)

theorem recoveryExponent_primrec (he : Primrec e) : Primrec (recoveryExponent e) :=
  padded_primrec (Primrec.nat_mul.comp (.const 3) he)

theorem recoveryExponent_mono (he : Monotone e) : Monotone (recoveryExponent e) :=
  padded_mono fun _ _ h => Nat.mul_le_mul_left _ (he h)

theorem recover_graph (cells : CellEstimate (Cost A) e u) (ho : IsOpen G) (hf : ContinuousOn f G)
    (hs : sectionGraph G f ⊆ Y) (hb : Y ⊆ Fin.init ⁻¹' G) (hd : Dense Yᶜ)
    (hn : n+1 ≤ F) (hG : Cost A n G F D) (hY : Cost A (n+1) Y F D) :
    Cost A (n+1) (sectionGraph G f) (padded u F) ((D+2)^recoveryExponent e F) := by
  obtain ⟨m,hm,P,hP⟩ := cells (n+1) 1 F D (fun _ => Y) (by decide) (fun _ => hY)
  obtain ⟨s,he⟩ := recover_cells P ho hf hs hb hd
  rw [he]
  have ht : n+1 ≤ u F + F := by omega
  have hcost := cost_union s P.part ht (fun i _ => (hP i).enlarge (Nat.le_add_right _ _) le_rfl)
  have hi : s.card ≤ m := by simpa using Finset.card_le_univ s
  have hm' : m ≤ (D+2)^(2*e F) := by
    rw [pow_mul]
    exact hm.trans (Nat.pow_le_pow_left (by nlinarith) _)
  have hh := Nat.mul_le_mul_right ((D+2)^e F) (hi.trans hm')
  rw [← pow_add,show 2*e F+e F = 3*e F by omega] at hh
  have hv := padding (fun F => 3*e F) F D
  change 64*((D+2)^(3*e F)+D+F+1) ≤ (D+2)^recoveryExponent e F at hv
  exact ((closure_cost ht hcost).inter hG.last).enlarge (by unfold padded; omega) (by omega)

end
end SharpLN.Triangular
