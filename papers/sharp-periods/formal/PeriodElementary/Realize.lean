module

public import PeriodElementary.Sparse

@[expose] public section

/-!
# Testing the realization graph in small ambient dimension
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Compactifying the coordinates with a polynomial test bound
-/

section Packed

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {a m n j : ℕ} {N : Budget}

theorem packing_cost {x y : RealSpace n → RealSpace m} (hx : PolyMap x 1) (hy : PolyMap y 1)
    (hm : Fits N j m) : Low N (j+2) (fun z => y z = pack (x z)) := by
  let C := SharpLN.Presentation.compressGraph m
  obtain ⟨s,hc,hd,he⟩ := SharpLN.Presentation.signs_compressGraph m
  have hs : Signs C (2*(m*3)) :=
    ⟨doubled s,doubled_decides he,(doubled_card s).trans (Nat.mul_le_mul_left _ hc),
      doubled_degree (fun p hp => (hd p hp).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))⟩
  have h : Fits N (j+2) (2*(m*3)) :=
    fits_mul (Fits.const (by decide)) (fits_mul hm (Fits.const (x := 3) (by decide)))
  refine ((Low.of_signs hs h).linear (hx.append hy)).iff (fun z => ?_)
  change SharpLN.Presentation.join (x z,y z) ∈ SharpLN.Presentation.compressGraph m ↔ _
  simp only [SharpLN.Presentation.compressGraph,mem_ofPred_eq,SharpLN.Presentation.left_join,
    SharpLN.Presentation.right_join,pack]

theorem packed_low {Q : Set (RealSpace (a+m))} (h : Low N j (· ∈ Q)) (ha : a+m ≤ N.dimension) :
    Low N (j+6) (· ∈ packed Q) := by
  have hm : Fits N j m := (by omega : m ≤ 2^20+N.dimension+N.tests) |>.trans (height_ge _ _)
  have hl := Copy.left (a+m) m
  have hr := Copy.right (a+m) m
  have hu := h.copy (((Copy.left a m).comp hl).append hr)
  have hv := packing_cost (hr.poly le_rfl) (((Copy.right a m).comp hl).poly le_rfl) hm
  have he := ((hu.widen (by omega : j ≤ j+2)).both hv).ex (by omega)
  refine he.iff (fun z => ?_)
  change (∃ y, Fin.append (initial (initial (Fin.append z y))) (suffix (Fin.append z y)) ∈ Q ∧
    suffix (initial (Fin.append z y)) = pack (suffix (Fin.append z y))) ↔ _
  simp only [initial_append,suffix_append,packed,mem_ofPred_eq]


variable {W : Set (RealSpace a)} {C : Chart W m} (G : Description C N j)

theorem Description.pull_pack {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector C.V}
    {y : RealSpace n → RealSpace m} (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1)
    (hy : PolyMap y 1) (hm : Fits N j m) (hn : n+m ≤ 16*(N.dimension+1)) :
    Low N (j+6) (fun z => G.test (t z) (x z) (pack (y z))) := by
  have hl := (Copy.left n m).poly le_rfl
  have hr := (Copy.right n m).poly le_rfl
  have hu := G.cost (comp_linear ht hl) (fun i => lin_comp (hx i) hl) hr
  have hv := packing_cost (comp_linear hy hl) hr hm
  have he := ((hu.widen (by omega : j ≤ j+2)).both hv).ex hn
  refine he.iff (fun z => ?_)
  change (∃ u, G.test (t (initial (Fin.append z u))) (x (initial (Fin.append z u))) (suffix (Fin.append z u)) ∧
    suffix (Fin.append z u) = pack (y (initial (Fin.append z u)))) ↔ _
  simp only [initial_append,suffix_append]
  exact ⟨fun ⟨_,h,he⟩ => he ▸ h,fun h => ⟨_,h,rfl⟩⟩

end Packed

/-!
## Passing tests from each support to the full graph
-/

section Support

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

namespace SmallSet

variable {V : Type} {k n : ℕ} (s : SmallSet V k)

def read (x : RealSpace k) (v : V) := if h : v ∈ s.val then x (s.number ⟨v,h⟩) else 0

def write (x : Vector V) (i : Fin k) := if h : ∃ v, s.number v = i then x h.choose.val else 0

theorem read_poly {f : RealSpace n → RealSpace k} (h : PolyMap f 1) (v : V) :
    Rep (fun z => s.read (f z) v) 1 := by
  by_cases hv : v ∈ s.val
  · simp only [read,hv,dite_true]; exact lin_comp (Rep.var _) h
  · simp only [read,hv,dite_false]; exact Rep.const _ _

theorem write_poly {f : RealSpace n → Vector V} (h : ∀ i, Rep (fun z => f z i) 1) :
    PolyMap (fun z => s.write (f z)) 1 := by
  apply Tests.of_rep
  intro i
  by_cases hv : ∃ v, s.number v = i
  · simp only [write,hv,dite_true]; exact h _
  · simp only [write,hv,dite_false]; exact Rep.const _ _

@[simp] theorem write_number (x : Vector V) (v : s.val) : s.write x (s.number v) = x v.val := by
  have hv : ∃ w, s.number w = s.number v := ⟨v,rfl⟩
  rw [write,dite_eq_left hv,s.number.injective hv.choose_spec]

variable [Fintype V]

theorem read_write (x : Vector V) (h : support x ⊆ s.val) : s.read (s.write x) = x := by
  funext v
  by_cases hv : v ∈ s.val
  · simp only [read,hv,dite_true,write_number]
  · simp only [read,hv,dite_false]
    exact (not_ne_iff.mp (fun he => hv (h ((mem_support _).mpr he)))).symm

variable {a m j : ℕ} {N : Budget}

theorem tests {P : RealSpace a → Vector V → RealSpace m → Prop}
    (hv : Fits N j (Fintype.card V)) (hk : k ≤ room N)
    (hs : ∀ t x y, P t x y → (support x).card ≤ k)
    (hP : ∀ s : SmallSet V k, Low N j (fun z : RealSpace ((a+k)+m) =>
      P (initial (initial z)) (s.read (suffix (initial z))) (suffix z)))
    {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector V} {y : RealSpace n → RealSpace m}
    (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1) (hy : PolyMap y 1) :
    Low N (j+3) (fun z => P (t z) (x z) (y z)) := by
  have hh (s : SmallSet V k) : Low N (j+2) (fun z =>
      s.read (s.write (x z)) = x z ∧ P (t z) (s.read (s.write (x z))) (y z)) := by
    have hu := s.write_poly hx
    have hl := (hP s).linear ((ht.append hu).append hy)
    simp only [initial_append,suffix_append] at hl
    have he := Low.eqs (s.read_poly hu) hx (show Fits N j 1 from one_le_height _ _)
    exact (he.iff (fun _ => funext_iff.symm)).both (hl.widen (Nat.le_succ j))
  refine (Low.any (count_fits hv hk) hh).iff (fun z => ?_)
  constructor
  · rintro ⟨s,he,h⟩; rwa [he] at h
  · intro h
    let s : SmallSet V k := ⟨support (x z),hs _ _ _ h⟩
    have he := s.read_write (x z) (Finset.Subset.rfl)
    exact ⟨s,he,by rwa [he]⟩

end SmallSet

end Support

/-!
## Testing the realization graph in small ambient dimension
-/

section Realize

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open Transport

variable {a m j n : ℕ} {N : Budget} {W : Set (RealSpace a)} {C : Chart W m}
  (G : Description C N j)

theorem Description.sparse_test (hn : a+m ≤ N.dimension)
    {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector C.V} {y : RealSpace n → RealSpace m}
    (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1) (hy : PolyMap y 1) :
    Low N (j+10) (fun z => x z ∈ C.shape ∧ G.test (t z) (x z) (pack (y z))) := by
  let P (t : RealSpace a) (x : Vector C.V) (y : RealSpace m) := x ∈ C.shape ∧ G.test t x (pack y)
  have hs (t x y) (h : P t x y) := G.sparse x h.1
  have hk := (by omega : m+1 ≤ 16*(N.dimension+1)).trans (limit_room N)
  refine SmallSet.tests (G.size.widen (by omega : j ≤ j+7)) hk hs ?_ ht hx hy
  intro s
  have hl := Copy.left (a+(m+1)) m
  have ht' := ((Copy.left a (m+1)).comp hl).poly le_rfl
  have hx' := s.read_poly (((Copy.right a (m+1)).comp hl).poly le_rfl)
  have hy' := (Copy.right (a+(m+1)) m).poly le_rfl
  have hm : Fits N j m := (by omega : m ≤ 2^20+N.dimension+N.tests) |>.trans (height_ge _ _)
  have h₁ := support_low hx' C.sub (saturated_downward C.down) G.size
  have h₂ := G.pull_pack ht' hx' hy' hm (by omega)
  exact (h₁.widen (by omega : j+3 ≤ j+6)).both h₂

theorem vector_card (C : Chart W m) (x : RealSpace C.dim) : (support (C.vector x)).card = (support x).card := by
  have h : (support (C.vector x)).map C.number.toEmbedding = support x := by
    ext i
    rw [Finset.mem_map,mem_support]
    constructor
    · rintro ⟨u,hu,rfl⟩; exact (mem_support (y := C.vector x) u).mp hu
    · intro hi
      refine ⟨C.number.symm i,(mem_support _).mpr ?_,C.number.apply_symm_apply i⟩
      simpa only [Chart.vector,Function.comp_apply,Equiv.apply_symm_apply] using hi
  rw [← h,Finset.card_map]

variable {X : Type} [TopologicalSpace X] {B : Bundle (RealSpace a) X} {F : Frame X m}
    (T : Trivialization F B C)

include G in
theorem model_sparse : Sparse T.model (m+1) := by
  intro x hx
  rw [← vector_card C x]
  exact G.sparse _ (T.lift ⟨x,hx⟩).2

theorem model_low {x : RealSpace n → RealSpace C.dim} (hx : ∀ i, Rep (fun z => x z i) 1)
    (hv : Fits N j C.dim) : Low N (j+3) (fun z => x z ∈ T.model) := by
  change Low _ _ (fun z => x z ∈ unionFaces (C.parts T.point _))
  rw [C.parts_eq T.domain]
  exact support_low (fun i => hx (C.number i)) ((C.sheet_sub T.point _).trans C.sub)
    (C.sheet_saturated T.domain T.point) hv

include G in
theorem graph (hW : Low N j (· ∈ W)) (hn : a+m ≤ N.dimension) :
    Signs (mapGraph (box W T.model) T.realize) (height N (j+11)) := by
  have hl := Copy.left (a+C.dim) m
  have ht := (Copy.left a C.dim).comp hl
  have hx := (Copy.right a C.dim).comp hl
  have hy := Copy.right (a+C.dim) m
  have h₁ := ((hW.copy ht).widen (by omega : j ≤ j+3)).both (model_low T (Rep.coordinate hx) G.size)
  have h₂ := G.sparse_test hn (ht.poly le_rfl) (fun i => Rep.coordinate hx (C.number i)) (hy.poly le_rfl)
  have h := (h₁.widen (by omega : j+4 ≤ j+10)).both h₂
  change Low _ _ (· ∈ mapGraph (box W T.model) T.realize)
  refine h.iff (fun z => ?_)
  change ((initial (initial z) ∈ W ∧ suffix (initial z) ∈ T.model) ∧ C.vector (suffix (initial z)) ∈ C.shape ∧
    G.test (initial (initial z)) (C.vector (suffix (initial z))) (pack (suffix z))) ↔
      initial z ∈ box W T.model ∧ suffix z = T.realize (initial z)
  refine and_congr_right (fun hh => ?_)
  have he := T.realize_eq ⟨_,hh.1⟩ ⟨_,hh.2⟩
  have hu : C.vector (suffix (initial z)) ∈ C.shape := (T.lift ⟨_,hh.2⟩).2
  simp only [append_split] at he
  rw [he,and_iff_right hu]
  exact T.reads G.base ⟨_,hh.1⟩ ⟨_,hh.2⟩ _

def realization (hW : Low N j (· ∈ W)) (hn : a+m ≤ N.dimension)
    (hr : C.Respects (F.image B.boundary))
    (hc : IsClosed {x : B.space T.point.val | x.val ∈ B.boundary T.point.val}) :
    (T.triangulation hr hc).Realization m (height N (j+11)) where
  coordinates := F.map
  source := T.model
  contains := Subset.rfl
  map := T.realize
  graph := graph G T hW hn
  agrees t ht x := T.realize_eq ⟨t,ht⟩ x

end Realize

end
end SharpPeriods.Elementary
