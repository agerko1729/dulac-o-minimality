module

public import PeriodElementary.Power

@[expose] public section

/-!
# Descriptions with small simplices and polynomially many tests
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Counting small supports without enumerating a powerset
-/

section Sparse

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V] {m : ℕ}

def Sparse (K : Set (Vector V)) (m : ℕ) := ∀ x ∈ K, (support x).card ≤ m

abbrev SmallSet (V : Type) (m : ℕ) := {s : Finset V // s.card ≤ m}

namespace SmallSet

def number (s : SmallSet V m) : s.val ↪ Fin m :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by rw [Fintype.card_coe]; exact s.2))

def table (s : SmallSet V m) (i : Fin m) : Option V :=
  if h : ∃ v, s.number v = i then some h.choose.val else none

omit [Fintype V] in
theorem table_mem (s : SmallSet V m) (v : V) : v ∈ s.val ↔ ∃ i, s.table i = some v := by
  constructor
  · intro h
    let u : s.val := ⟨v,h⟩
    have hu : ∃ w, s.number w = s.number u := ⟨u,rfl⟩
    refine ⟨s.number u,?_⟩
    rw [table,dite_eq_left hu,s.number.injective hu.choose_spec]
  · rintro ⟨i,hi⟩
    unfold table at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose.property

theorem count (V : Type) [Fintype V] (m : ℕ) : Fintype.card (SmallSet V m) ≤ (Fintype.card V+1)^m := by
  have he : Function.Injective (table : SmallSet V m → Fin m → Option V) := by
    intro s t h
    apply Subtype.ext
    ext v
    rw [table_mem,table_mem,h]
  simpa only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] using Fintype.card_le_of_injective _ he

theorem count_fits {N : Budget} {j : ℕ} (hv : Fits N j (Fintype.card V)) (hm : m ≤ room N) :
    Fits N (j+2) (Fintype.card (SmallSet V m)) :=
  ((fits_add hv (Fits.const (x := 1) (by decide))).power hm).down (count V m)

end SmallSet

end Sparse

/-!
## A prism adds at most one vertex to any simplex
-/

section Bands

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} [Fintype V] {m k i : ℕ} {K : Set (Vector V)}

theorem Sparse.face (h : Sparse K m) {F : Face V} (hF : F ∈ faces K) : F.val.card ≤ m := by
  obtain ⟨x,hx,he⟩ := hF
  rw [← he]
  exact h x hx

theorem Sparse.flags (h : Sparse K m) : Sparse (core (faces K)) m := by
  intro x hx
  let f (F : support x) : Fin m := ⟨F.val.val.card-1,by
    have hh := h.face (hx.2.2 _ ((mem_support F.val).mp F.2))
    have hp := Finset.card_pos.mpr F.val.2
    omega⟩
  have hi : Function.Injective f := by
    intro s t he
    have he' : s.val.val.card = t.val.val.card := by
      have hh : s.val.val.card-1 = t.val.val.card-1 := congrArg Fin.val he
      have hs := Finset.card_pos.mpr s.val.2
      have ht := Finset.card_pos.mpr t.val.2
      omega
    apply Subtype.ext
    apply Subtype.ext
    rcases hx.2.1 _ _ ((mem_support _).mp s.2) ((mem_support _).mp t.2) with h | h
    · exact Finset.eq_of_subset_of_card_le h he'.ge
    · exact (Finset.eq_of_subset_of_card_le h he'.le).symm
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem band_card {H : Heights V k} {x : Vector (Node V k)} (hx : 0 ≤ x) (h : H.Band i x) :
    (support x).card ≤ (support (rowSum x)).card + 1 := by
  let row (s : support x) : support (rowSum x) :=
    ⟨s.val.1,(mem_support _).mpr ((rowSum.ne_iff hx _).mpr ⟨s.val.2,(mem_support _).mp s.2⟩)⟩
  let extra (s : support x) := s.val.2 ≠ H.site i s.val.1 ∧ x (s.val.1,H.site i s.val.1) ≠ 0
  have sites (s : support x) := h.sites s.val.1 s.val.2 ((mem_support _).mp s.2)
  have mixed (s : support x) (he : extra s) : ¬ H.Pure i x s.val.1 ∧ ¬ H.Pure (i+1) x s.val.1 := by
    refine ⟨fun hh => he.1 (hh _ ((mem_support _).mp s.2)),?_⟩
    exact fun hh => he.1 ((hh _ ((mem_support _).mp s.2)).trans (hh _ he.2).symm)
  let f (s : support x) := if extra s then none else some (row s)
  have hi : Function.Injective f := by
    intro s t he
    unfold f at he
    split_ifs at he with hs ht ht
    · have hu : Heights.order s.val.1 = Heights.order t.val.1 := by
        rcases lt_trichotomy (Heights.order s.val.1) (Heights.order t.val.1) with hu | hu | hu
        · exact False.elim ((h.staircase _ _ hu).elim (mixed s hs).2 (mixed t ht).1)
        · exact hu
        · exact False.elim ((h.staircase _ _ hu).elim (mixed t ht).2 (mixed s hs).1)
      have hv := (Fintype.equivFin V).injective (Fin.ext hu)
      exact Subtype.ext (Prod.ext hv (((sites s).resolve_left hs.1).trans
        ((congrArg (H.site (i+1)) hv).trans ((sites t).resolve_left ht.1).symm)))
    · have hv : s.val.1 = t.val.1 := congrArg Subtype.val (Option.some.inj he)
      refine Subtype.ext (Prod.ext hv ?_)
      by_cases hb : x (s.val.1,H.site i s.val.1) ≠ 0
      · have hp : s.val.2 = H.site i s.val.1 := by_contra (fun hp => hs ⟨hp,hb⟩)
        have hq : t.val.2 = H.site i t.val.1 := by_contra (fun hq => ht ⟨hq,hv ▸ hb⟩)
        rw [hp,hq,hv]
      · have hh (z : support x) (hz : z.val.1 = s.val.1) : z.val.2 = H.site (i+1) z.val.1 := by
          apply (sites z).resolve_left
          intro hp
          have h' : x (z.val.1,z.val.2) ≠ 0 := (mem_support _).mp z.2
          rw [hp,hz] at h'
          exact hb h'
        rw [hh s rfl,hh t hv.symm,hv]
  simpa only [Fintype.card_coe,Fintype.card_option] using Fintype.card_le_of_injective f hi

theorem Sparse.prism (h : Sparse K m) (H : Heights V k) : Sparse (H.complex K) (m+1) := by
  rintro x ⟨hx,hy,_,_,hb⟩
  exact (band_card hx.1 hb).trans (Nat.add_le_add_right (h _ hy) 1)

end Bands

/-!
## Removing unused barycentric coordinates
-/

section Expand

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {V : Type} {K : Set (Vector V)}

def Used (K : Set (Vector V)) : Set V := {v | ∃ x ∈ K, x v ≠ 0}

def expand {U : Set V} (x : Vector U) : Vector V := fun v => if h : v ∈ U then x ⟨v,h⟩ else 0

namespace expand

variable {U : Set V} {x : Vector U}

@[simp] theorem at_mem (x : Vector U) (v : U) : expand x v.val = x v := by
  simp only [expand,v.2,dite_true]

theorem inj : Function.Injective (expand : Vector U → Vector V) := by
  intro x y h
  funext v
  rw [← at_mem x v,← at_mem y v,h]

theorem continuous : Continuous (expand : Vector U → Vector V) := by
  apply continuous_pi
  intro v
  by_cases h : v ∈ U
  · simpa only [expand,h,dite_true] using continuous_apply (A := fun _ : U => ℝ) (⟨v,h⟩ : U)
  · simp only [expand,h,dite_false]; exact continuous_const

theorem poly {n : ℕ} {f : RealSpace n → Vector U} (h : ∀ i, Rep (fun z => f z i) 1) (v : V) :
    Rep (fun z => expand (f z) v) 1 := by
  by_cases hv : v ∈ U
  · simpa only [expand,hv,dite_true] using h ⟨v,hv⟩
  · simp only [expand,hv,dite_false]; exact Rep.const 0 1

theorem onto {z : Vector V} (h : ∀ v, z v ≠ 0 → v ∈ U) : expand (fun u : U => z u.val) = z := by
  funext v
  by_cases hv : v ∈ U
  · simp only [expand,hv,dite_true]
  · simp only [expand,hv,dite_false]; exact (not_ne_iff.mp (mt (h v) hv)).symm

theorem used {z : Vector V} (h : z ∈ K) : expand (fun u : Used K => z u.val) = z :=
  onto fun _ hv => ⟨z,h,hv⟩

variable [Fintype V]

theorem supports (x : Vector U) : support (expand x) = (support x).map (Function.Embedding.subtype _) := by
  ext v
  rw [mem_support,Finset.mem_map]
  constructor
  · intro hz
    have hv : v ∈ U := by_contra (fun hv => hz (by simp only [expand,hv,dite_false]))
    exact ⟨⟨v,hv⟩,(mem_support _).mpr (by simpa only [expand,hv,dite_true] using hz),rfl⟩
  · rintro ⟨i,hi,rfl⟩
    change expand x i.val ≠ 0
    rw [at_mem]
    exact (mem_support _).mp hi

theorem std_iff : expand x ∈ std V ↔ x ∈ std U := by
  have hz (v : {v // v ∉ U}) : expand x v.val = 0 := by simp only [expand,v.2,dite_false]
  have hs : ∑ v, expand x v = ∑ v, x v := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
    simp only [at_mem,hz,Finset.sum_const_zero,add_zero]
  change ((∀ v, 0 ≤ expand x v) ∧ _) ↔ ((∀ v, 0 ≤ x v) ∧ _)
  rw [hs]
  refine and_congr_left fun _ => ⟨fun h v => by rw [← at_mem x v]; exact h _,fun h v => ?_⟩
  unfold expand
  split
  · exact h _
  · exact le_rfl

theorem down (h : Downward K) : Downward ((expand : Vector U → Vector V) ⁻¹' K) := by
  intro x hx y hy he
  apply h _ hx _ (std_iff.mpr hy)
  rw [supports,supports]
  exact Finset.map_subset_map.mpr he

theorem sparse {m : ℕ} (h : Sparse K m) : Sparse ((expand : Vector U → Vector V) ⁻¹' K) m := by
  intro x hx
  simpa only [supports,Finset.card_map] using h (expand x) hx

end expand

end Expand

/-!
## A chart using only vertices of its simplices
-/

section Trim

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {a m d j : ℕ} {N : Budget} {W : Set (RealSpace a)} (C : Chart W m)

def inner := (expand : Vector (Used C.shape) → _) ⁻¹' C.shape

def includePoint (x : inner C) : C.shape := ⟨expand x.val,x.2⟩

theorem include_continuous : Continuous (includePoint C) :=
  (expand.continuous.comp continuous_subtype_val).subtype_mk _

theorem include_inj : Function.Injective (includePoint C) :=
  fun _ _ h => Subtype.ext (expand.inj (congrArg Subtype.val h))

theorem include_onto : Function.Surjective (includePoint C) := by
  intro x
  let y : Vector (Used C.shape) := fun u => x.val u.val
  have he : expand y = x.val := expand.used x.2
  have hy : y ∈ inner C := by change expand y ∈ C.shape; rw [he]; exact x.2
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

abbrev trim : Chart W m where
  V := Used C.shape
  shape := inner C
  sub _ h := expand.std_iff.mp (C.sub h)
  down := expand.down C.down
  map z := C.map (z.1,includePoint C z.2)
  continuous := C.continuous.comp (continuous_fst.prodMk ((include_continuous C).comp continuous_snd))
  inj x y he hm := by
    have h := C.inj (x.1,includePoint C x.2) (y.1,includePoint C y.2) he hm
    exact Prod.ext he (include_inj C (congrArg Prod.snd h))
  covers w y hy := by
    obtain ⟨x,he⟩ := C.covers w y hy
    obtain ⟨u,rfl⟩ := include_onto C x
    exact ⟨u,he⟩

theorem trim_respects {Q : Set (RealSpace (a+m))} (h : C.Respects Q) : (trim C).Respects Q := by
  intro x y he
  apply h (x.1,includePoint C x.2) (y.1,includePoint C y.2)
  change support (expand (U := Used C.shape) x.2.val) = support (expand (U := Used C.shape) y.2.val)
  rw [expand.supports,expand.supports,he]

variable {C} {s : Finset (RPoly (a+(m+1)))} {c : Sheet m s d} (E : Extension C c)

theorem upper_sparse (h : Sparse C.shape (m+1)) : Sparse (trim E.upper).shape (m+1+1) :=
  expand.sparse (h.flags.prism (E.heights.samples E.point C.down))

theorem upper_card (h : Sparse C.shape (m+1)) :
    (trim E.upper).dim ≤ Fintype.card (SmallSet C.V (m+1)) * (c.order+2) := by
  have bound (v : Used E.shape) : v.val.1.val.card ≤ m+1 := by
    obtain ⟨x,hx,hv⟩ := v.2
    exact h.face (hx.2.1.2.2 v.val.1 ((rowSum.ne_iff hx.1.1 _).mpr ⟨v.val.2,hv⟩))
  let f (v : Used E.shape) : SmallSet C.V (m+1) × Fin (c.order+2) := (⟨v.val.1.val,bound v⟩,v.val.2)
  have hi : Function.Injective f := by
    intro x y he
    have hf := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) he)) hf)
  change Fintype.card (Used E.shape) ≤ _
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective f hi

theorem upper_fits (h : Sparse C.shape (m+1)) (hn : a+(m+1) ≤ N.dimension)
    (hd : Fits N j d) (hv : Fits N j C.dim) : Fits N (j+3) (trim E.upper).dim := by
  have h₁ := SmallSet.count_fits hv ((by omega : m+1 ≤ 16*(N.dimension+1)).trans (limit_room N))
  have h₂ := fits_add ((fits_mul hd hd).down c.order_le) (Fits.const (x := 2) (by decide))
  exact (fits_mul h₁ h₂).down (upper_card E h)

end Trim

/-!
## Descriptions with small simplices and polynomially many tests
-/

section Desc

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical

variable {a m j : ℕ} {N : Budget} {W : Set (RealSpace a)} (C : Chart W m)

structure Description (N : Budget) (j : ℕ) where
  sparse : Sparse C.shape (m+1)
  size : Fits N j C.dim
  test : RealSpace a → Vector C.V → RealSpace m → Prop
  computes : ∀ (u : W) z y, test u.val z y ↔ ∃ hz : z ∈ C.shape, C.map (u,⟨z,hz⟩) = y
  cost : ∀ {n : ℕ} {t : RealSpace n → RealSpace a} {x : RealSpace n → Vector C.V}
    {y : RealSpace n → RealSpace m}, PolyMap t 1 → (∀ i, Rep (fun z => x z i) 1) → PolyMap y 1 →
    Low N j (fun z => test (t z) (x z) (y z))

namespace Description

variable {C} (D : Description C N j)

def widen {k : ℕ} (h : j ≤ k) : Description C N k :=
  ⟨D.sparse,D.size.widen h,D.test,D.computes,fun ht hx hy => (D.cost ht hx hy).widen h⟩

def original {t k : ℕ} (h : Size.Fits t k (height N j)) : C.Description t k :=
  ⟨D.size.trans h,D.test,D.computes,fun ht hx hy => Signs.mono (D.cost ht hx hy) h⟩

def base : C.Description (height N j) 0 := D.original (Size.Fits.start le_rfl)

end Description

def point_description (W : Set (RealSpace a)) (N : Budget) (j : ℕ) : Description (Chart.point W) N (j+3) where
  sparse x _ := by
    change (support x).card ≤ 1
    apply (Finset.card_le_univ _).trans
    exact (Fintype.card_fin 1).le
  size := by
    change Fits _ _ (Fintype.card (Fin 1))
    rw [Fintype.card_fin]
    exact one_le_height _ _
  test _ x _ := x ∈ (Chart.point W).shape
  computes _ _ _ := ⟨fun hx => ⟨hx,Subsingleton.elim _ _⟩,fun ⟨hx,_⟩ => hx⟩
  cost _ hx _ := support_low hx (Chart.point W).sub (saturated_downward (Chart.point W).down) (by
    change Fits _ _ (Fintype.card (Fin 1))
    rw [Fintype.card_fin]
    exact one_le_height _ _)

end Desc

end
end SharpPeriods.Elementary
