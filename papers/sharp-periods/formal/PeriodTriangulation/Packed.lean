module

public import PeriodTriangulation.Chart
public import PeriodTriangulation.Table
public import SharpLN.CompressGraph

@[expose] public section

/-!
# Compactifying the fiber coordinates

Use the increasing homeomorphism onto the open
interval. Quantify only the fiber tuple when taking
images or pulling back a graph.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Triangulating

open SharpLN.LN Set MeasureTheory Boxes Cycles Cycles.Size
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {a m n N j : ℕ}

abbrev pack (y : RealSpace m) := SharpLN.Presentation.mapped SharpLN.Presentation.compress y

theorem pack_embedding (m : ℕ) : Topology.IsEmbedding (pack (m := m)) :=
  SharpLN.Presentation.mapped_embedding m

theorem pack_mem (x : RealSpace m) : pack x ∈ cube m := fun i =>
  ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ((SharpLN.Presentation.mapped_box x).1 i),
    (SharpLN.Presentation.mapped_box x).2 i⟩

def packed (Q : Set (RealSpace (a+m))) : Set (RealSpace (a+m)) :=
  {x | ∃ y, Fin.append (initial x) y ∈ Q ∧ suffix x = pack y}

theorem packed_mem (Q : Set (RealSpace (a+m))) (t : RealSpace a) (y : RealSpace m) :
    Fin.append t (pack y) ∈ packed Q ↔ Fin.append t y ∈ Q := by
  simp only [packed,mem_ofPred_eq,initial_append,suffix_append,(pack_embedding m).injective.eq_iff]
  exact ⟨fun ⟨_,h,he⟩ => he.symm ▸ h,fun h => ⟨y,h,rfl⟩⟩

theorem packed_mono {P Q : Set (RealSpace (a+m))} (h : P ⊆ Q) : packed P ⊆ packed Q :=
  fun _ ⟨y,hp,hy⟩ => ⟨y,h hp,hy⟩

theorem packing_cost {x y : RealSpace n → RealSpace m} (hx : PolyMap x 1) (hy : PolyMap y 1)
    (hm : Fits N j m) : Low N (j+2) (fun z => y z = pack (x z)) := by
  let C := SharpLN.Presentation.compressGraph m
  obtain ⟨s,hc,hd,he⟩ := SharpLN.Presentation.signs_compressGraph m
  have hs : Signs C (2*(m*3)) :=
    ⟨doubled s,doubled_decides he,(doubled_card s).trans (Nat.mul_le_mul_left _ hc),
      doubled_degree (fun p hp => (hd p hp).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))⟩
  have h : Fits N (j+2) (2*(m*3)) :=
    ((Fits.two N).mul (hm.mul (Fits.const N (x := 3) (by decide)))).widen (by omega)
  refine ((Low.of_signs hs h).linear (hx.append hy)).iff (fun z => ?_)
  change SharpLN.Presentation.join (x z,y z) ∈ SharpLN.Presentation.compressGraph m ↔ _
  simp only [SharpLN.Presentation.compressGraph,mem_ofPred_eq,SharpLN.Presentation.left_join,
    SharpLN.Presentation.right_join,pack]

theorem packed_low {Q : Set (RealSpace (a+m))} (h : Low N j (· ∈ Q)) (ha : Fits N j (a+m)) :
    Low N (j+6) (· ∈ packed Q) := by
  have hm : Fits N j m := (Nat.le_add_left _ _).trans ha
  have hl := Copy.left (a+m) m
  have hr := Copy.right (a+m) m
  have hu := h.copy (((Copy.left a m).comp hl).append hr)
  have hv := packing_cost (hr.poly le_rfl) (((Copy.right a m).comp hl).poly le_rfl) hm
  have he := ((hu.widen (by omega : j ≤ j+2)).both hv).ex ((fits_add ha hm).widen (by omega))
  refine he.iff (fun z => ?_)
  change (∃ y, Fin.append (initial (initial (Fin.append z y))) (suffix (Fin.append z y)) ∈ Q ∧
    suffix (initial (Fin.append z y)) = pack (suffix (Fin.append z y))) ↔ _
  simp only [initial_append,suffix_append,packed,mem_ofPred_eq]

namespace Chart

variable {W : Set (RealSpace a)} {C : Chart W m} (G : C.Description N j)

theorem Description.pull_pack {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector C.V}
    {y : RealSpace n → RealSpace m} (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1)
    (hy : PolyMap y 1) (hm : Fits N j m) (hn : Fits N j n) :
    Low N (j+6) (fun z => G.test (t z) (x z) (pack (y z))) := by
  have hl := (Copy.left n m).poly le_rfl
  have hr := (Copy.right n m).poly le_rfl
  have hu := G.cost (comp_linear ht hl) (fun i => lin_comp (hx i) hl) hr
  have hv := packing_cost (comp_linear hy hl) hr hm
  have he := ((hu.widen (by omega : j ≤ j+2)).both hv).ex ((fits_add hn hm).widen (by omega))
  refine he.iff (fun z => ?_)
  change (∃ u, G.test (t (initial (Fin.append z u))) (x (initial (Fin.append z u))) (suffix (Fin.append z u)) ∧
    suffix (Fin.append z u) = pack (y (initial (Fin.append z u)))) ↔ _
  simp only [initial_append,suffix_append]
  exact ⟨fun ⟨_,h,he⟩ => he ▸ h,fun h => ⟨_,h,rfl⟩⟩

end Chart


end SharpPeriods.Triangulating
