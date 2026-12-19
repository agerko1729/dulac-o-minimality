module

public import PeriodElementary.Heights
public import PeriodElementary.Power

@[expose] public section

/-!
# Counting only active sublists that occur in parameter space
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Polynomial tests for a marked height and the minimizing predicate
-/

section Unary

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

variable {n m j q d : ℕ} {N : Budget}

theorem Low.picks {f : RealSpace n → ℝ → ℝ} (hf : polynomialIn f d)
    {g : RealSpace m → RealSpace n} {u a b : RealSpace m → ℝ}
    (hg : PolyMap g 1) (ha : Rep a 1) (hb : Rep b 1) (hu : Rep u 1)
    (hd : Fits N j d) (hm : m+1 ≤ 16*(N.dimension+1)) :
    Low N (j+6) (fun z => Minima.Picks (f (g z)) (a z) (b z) (u z)) := by
  have ho : Fits N j 1 := one_le_height _ _
  have hi := (Copy.init m).poly le_rfl
  have hl := Rep.var (Fin.last m)
  have he := (Low.le ha hu ho).both (Low.le hu hb ho)
  have hz := (Low.le (lin_comp ha hi) hl ho).both (Low.le hl (lin_comp hb hi) ho)
  have hd' := fits_mul ((Fits.two N).widen (Nat.zero_le j)) hd
  have h₁ := (lin_comp (hf.at hg hu) hi).power 2
  have h₂ := (hf.at (comp_linear hg hi) hl).power 2
  have hc := (hz.implies (Low.le h₁ h₂ hd')).last hm
  refine ((he.widen (by omega : j+1 ≤ j+5)).both hc).iff (fun z => ?_)
  simp only [Minima.Picks,mem_Icc,Fin.init_snoc,Fin.snoc_last,sq_le_sq]

namespace Jet

variable {S : Set (RealSpace n)} {T : Tower S q} (M : T.Model d)
    {g : RealSpace m → RealSpace n} {u : RealSpace m → ℝ}

def Relation (T : Tower S q) (g : RealSpace m → RealSpace n) (u : RealSpace m → ℝ)
    (x y : RealSpace m) :=
  ∀ (hx : g x ∈ S) (hy : g y ∈ S), Match T ⟨_,hx⟩ ⟨_,hy⟩ (u x) (u y)

include M in
theorem unary (hd : Fits N j d) (hq : Fits N j q) (hg : PolyMap g 1) (hu : Rep u 1) :
    Knows N (j+4) (Relation T g u) := by
  have ho : Fits N j 1 := one_le_height _ _
  have hl := Knows.test (Low.eq hu (Rep.const (-1) _) ho)
  have hr := Knows.test (Low.eq hu (Rep.const 1 _) ho)
  have hz := Knows.test ((Low.le (Rep.const (-1) _) hu ho).both (Low.le hu (Rep.const 1 _) ho))
  have ha := (hz.widen (by omega : j+1 ≤ j+2)).both (hl.both hr)
  have hc : Fits N (j+2) (Fintype.card (Fin (q+1))) := by
    rw [Fintype.card_fin]
    exact (fits_add hq ho).widen (by omega)
  have hh := Knows.all hc (fun i : Fin (q+1) => Knows.signs ((M.poly i.val).at hg hu) hd)
  refine (ha.both hh).map (fun x y h hx hy => ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩)
  intro i hi
  rw [← M.agrees i ⟨_,hx⟩,← M.agrees i ⟨_,hy⟩]
  exact h.2 ⟨i,by omega⟩

end Jet

end Unary

/-!
## One projection of three heights suffices for all derivative orders
-/

section Triple

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

namespace Jet

variable {n j q d : ℕ} {N : Budget} {S : Set (RealSpace n)} {T : Tower S q} (M : T.Model d)

def values (t : Fin 3) (x : RealSpace (n+3)) := suffix x t

def Picks (i : ℕ) (x : RealSpace (n+3)) := Minima.Picks (M.f i (initial x)) (values 0 x) (values 1 x) (values 2 x)

def triples (x y : RealSpace (n+3)) :=
  (∀ i : Fin 3, Relation T initial (values i) x y) ∧ ∀ k : Fin (q+1), Picks M k x ↔ Picks M k y

theorem triple_cost (hd : Fits N j d) (hq : Fits N j q) (hn : n ≤ N.dimension) :
    Knows N (j+8) (triples M) := by
  have hl := (Copy.left n 3).poly le_rfl
  have hr (i) : Rep (values (n := n) i) 1 := Rep.coordinate (Copy.right n 3) i
  have ht : Fits N (j+4) (Fintype.card (Fin 3)) := by rw [Fintype.card_fin]; exact Fits.const (by decide)
  have hh := Knows.all ht (fun i => unary M hd hq hl (hr i))
  have hc : Fits N (j+6) (Fintype.card (Fin (q+1))) := by
    rw [Fintype.card_fin]
    exact (fits_add hq (Fits.const (x := 1) (by decide))).widen (by omega)
  have hp (i : Fin (q+1)) : Low N (j+6) (Picks M i) :=
    Low.picks (M.poly i) hl (hr 0) (hr 1) (hr 2) hd (by omega)
  exact (hh.widen (by omega : j+5 ≤ j+7)).both (Knows.all hc (fun i => Knows.test (hp i)))

theorem match_triples (x y : S) (h : ∀ u : RealSpace 3, ∃ v, triples M (Fin.append x.val u) (Fin.append y.val v)) :
    Triple T x y := by
  intro a b u
  obtain ⟨v,hv,hp⟩ := h ![a,b,u]
  simp only [Relation,values,initial_append,suffix_append] at hv
  simp only [Picks,values,initial_append,suffix_append,M.agrees] at hp
  refine ⟨v 0,v 1,v 2,hv 0 x.property y.property,hv 1 x.property y.property,hv 2 x.property y.property,
    fun i hi => (hp ⟨i,by omega⟩).mp⟩


include M in
theorem graph (hd : Fits N j d) (hq : Fits N j q) (hn : n ≤ N.dimension)
    (hS : Low N j (· ∈ S)) (i : ℕ) :
    Low N (j+16) (fun z : RealSpace (n+1) => ∃ h : Fin.init z ∈ S, T.levels.val i ⟨_,h⟩ = z (Fin.last n)) := by
  have ht := (triple_cost M hd hq hn).project (by omega : n+3 ≤ 4*(N.dimension+1))
  have hl := unary M hd hq ((Copy.init n).poly le_rfl) (Rep.var (Fin.last n))
  have ha := ((Knows.test (hS.copy (Copy.init n))).widen (by omega : j ≤ j+4)).both hl
  have he := ((ha.widen (by omega : j+5 ≤ j+13)).both (ht.copy (Copy.init n))).widen (by omega : j+14 ≤ j+16)
  apply he.low
  intro x y h
  have hp (hx : Fin.init x ∈ S) (hy : Fin.init y ∈ S) :=
    (match_triples M ⟨_,hx⟩ ⟨_,hy⟩ h.2).reads i (h.1.2 hx hy)
  exact ⟨fun ⟨hx,he⟩ => ⟨_,(hp hx (h.1.1.mp hx)).mp he⟩,
    fun ⟨hy,he⟩ => ⟨_,(hp (h.1.1.mpr hy) hy).mpr he⟩⟩

end Jet

end Triple

/-!
## Testing two selected levels at a time
-/

section Pairs

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

namespace Jet

variable {n m j q d : ℕ} {N : Budget} {S : Set (RealSpace n)} {T : Tower S q} (M : T.Model d)

include M in
theorem at_pair (hd : Fits N j d) (hq : Fits N j q) (hn : n ≤ N.dimension)
    (hS : Low N j (· ∈ S)) (i k : ℕ) {g : RealSpace m → RealSpace n} (hg : PolyMap g 1)
    (hm : m+2 ≤ 16*(N.dimension+1)) {P : RealSpace m → ℝ → ℝ → Prop}
    (hP : Low N (j+17) (fun z : RealSpace (m+2) => P (initial z) (suffix z 0) (suffix z 1))) :
    Low N (j+21) (fun x => ∃ hx : g x ∈ S, P x (T.levels.val i ⟨_,hx⟩) (T.levels.val k ⟨_,hx⟩)) := by
  have hl := comp_linear hg ((Copy.left m 2).poly le_rfl)
  have he (t : ℕ) (u : Fin 2) : Low N (j+16) (fun z : RealSpace (m+2) =>
      ∃ hx : g (initial z) ∈ S, T.levels.val t ⟨_,hx⟩ = suffix z u) := by
    have h := (graph M hd hq hn hS t).linear (snoc_linear hl (Rep.coordinate (Copy.right m 2) u))
    simpa only [Fin.init_snoc,Fin.snoc_last] using h
  refine ((((he i 0).both (he k 1)).both hP).ex hm).iff (fun x => ?_)
  simp only [initial_append,suffix_append]
  constructor
  · rintro ⟨z,⟨⟨h,hi⟩,⟨_,hk⟩⟩,hp⟩
    exact ⟨h,by rw [hi,hk]; exact hp⟩
  · rintro ⟨h,hp⟩
    exact ⟨![T.levels.val i ⟨_,h⟩,T.levels.val k ⟨_,h⟩],⟨⟨h,rfl⟩,⟨h,rfl⟩⟩,hp⟩

end Jet

end Pairs

/-!
## Testing the guard, level ties and signs on a sheet
-/

section Guard

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open MvPolynomial SharpLN.Delineation

variable {a m d j : ℕ} {N : Budget} {s : Finset (RPoly (a+(m+1)))}
  (c : Sheet m s d) (hs : ListBound s d) (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d)
open Sheet

include hs hn hd in
theorem blank_cost (p : s) : Low N (j+4) (· ∈ blank p.val) := by
  have hp : Rep (fun z => eval z p.val) d := ⟨p.val,hs.degree _ p.2,fun _ => rfl⟩
  exact (Low.eq hp (Rep.const 0 d) hd).every (by omega)

include hs hn hd in
theorem valid_cost : Low N (j+9) (· ∈ c.valid) := by
  classical
  have hb (p : s) : Low N (j+4) (fun t => p.val ∉ c.active → t ∈ blank p.val) := by
    by_cases h : p.val ∈ c.active
    · exact (Low.always True).iff (fun _ => by simp [h])
    exact (blank_cost hs hn hd p).iff (fun _ => by simp [h])
  have hc : Fits N j (Fintype.card ↥s) := by rw [Fintype.card_coe]; exact hd.down hs.card
  have he := Low.all (hc.widen (by omega : j ≤ j+4)) hb
  have hp := c.axis.jet_poly _ (product_le hs c.subset) c.order
  have h₁ := (Low.eq hp (Rep.const 0 (d*d)) (fits_mul hd hd)).neg
  have h₂ := h₁.last (by omega)
  have h₃ := h₂.every (by omega)
  refine ((he.widen (by omega : j+5 ≤ j+8)).both h₃).iff (fun z => ?_)
  simp only [valid,Axis.Good,mem_ofPred_eq,Fin.init_snoc,Fin.snoc_last]
  exact and_congr_left (fun _ => ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h _ p.2⟩)

include hs hd in
theorem label_count : Fits N (j+4) (Fintype.card c.label) := by
  simp only [label,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  have h := fits_add ((fits_mul hd hd).down c.order_le) (Fits.const (x := 2) (by decide))
  have ht := fits_mul (Fits.const (x := 2) (by decide)) (hd.down hs.card)
  exact fits_add (fits_mul h h) (fits_mul h (ht.widen (by omega)))

include hs hn hd in
theorem sheet_pair {n : ℕ} {g : RealSpace n → RealSpace (a+m)} (hg : PolyMap g 1)
    (h₀ : n+2 ≤ 16*(N.dimension+1)) (i k : ℕ) {P : RealSpace n → ℝ → ℝ → Prop}
    (hP : Low N (j+26) (fun z : RealSpace (n+2) => P (initial z) (suffix z 0) (suffix z 1))) :
    Low N (j+30) (fun x => ∃ hx : g x ∈ c.base, P x (c.heights.val i ⟨_,hx⟩) (c.heights.val k ⟨_,hx⟩)) := by
  have hS := (valid_cost c hs hn hd).copy (Copy.left a m)
  have hh := (fits_mul hd hd).widen (by omega : j+1 ≤ j+9)
  exact Jet.at_pair (c.model hs) hh (hh.down c.order_le) (by omega) hS i k hg h₀ hP

include hs hn hd in
theorem sign_cost (e : c.label) : Low N (j+30) (· ∈ c.signRegion e) := by
  have ho : Fits N j 1 := one_le_height _ _
  have hi : PolyMap (fun x : RealSpace (a+m) => x) 1 := Tests.of_rep Rep.var
  have hr (l : Fin 2) := Rep.coordinate (Copy.right (a+m) 2) l
  rcases e with ⟨i,k⟩ | ⟨i,b,p⟩
  · exact sheet_pair c hs hn hd hi (by omega) i k (P := fun _ u v => u = v)
      ((Low.eq (hr 0) (hr 1) ho).widen (by omega))
  · let f (u v : ℝ) := if b then (u+v)*(1/2 : ℝ) else u
    have hf : Rep (fun z : RealSpace ((a+m)+2) => f (suffix z 0) (suffix z 1)) 1 := by
      cases b
      · exact hr 0
      · exact ((hr 0).add (hr 1)).mul (Rep.const _ 0)
    have h : Rep (fun z => eval z p.val) d := ⟨_,hs.degree _ p.2,fun _ => rfl⟩
    have h' := c.axis.place_linear ((Copy.left (a+m) 2).poly le_rfl) hf
    exact sheet_pair c hs hn hd hi (by omega) i (i.val+1) (P := fun z u v => 0 < eval (c.axis.place z (f u v)) p.val)
      ((Low.lt (Rep.const 0 _) (lin_comp h h') hd).widen (by omega))

end Guard

/-!
## Counting only active sublists that occur in parameter space
-/

section Sheets

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open MvPolynomial SharpLN.Delineation Sheet
open scoped Classical

variable {a m d j : ℕ} {N : Budget} {s : Finset (RPoly (a+(m+1)))}

theorem choices (hs : ListBound s d) (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d) :
    ∃ (I : Type) (_ : Fintype I) (f : I → Sheet m s d),
      Fits N (j+8) (Fintype.card I) ∧ ∀ w, ∃ i, w ∈ (f i).valid := by
  have hc : Fits N j (Fintype.card ↥s) := by rw [Fintype.card_coe]; exact hd.down hs.card
  obtain ⟨t,ht,he⟩ := common (blank_cost hs hn hd) (hc.widen (by omega))
  choose r hr using fun i : Realized t => i.property
  let I := Realized t × Axis m (d*d) × Fin (d*d+1)
  let u (w : RealSpace a) := s.filter (fun p => w ∉ blank p)
  have hu w : u w ⊆ s := Finset.filter_subset _ _
  let f (i : I) : Sheet m s d := (⟨u (r i.1),Finset.mem_powerset.mpr (hu _)⟩,i.2)
  refine ⟨I,inferInstance,f,?_,?_⟩
  · have hk := fits_add (fits_mul hd hd) (Fits.const (x := 1) (by decide))
    have hl := fits_mul (hk.power ((by omega : m+1 ≤ 16*(N.dimension+1)).trans (limit_room N)))
      (hk.widen (by omega : j+2 ≤ j+3))
    simp only [I,Triangulating.Axis,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Directions.card_grid]
    exact fits_mul (realized_card ht (by omega)) (hl.widen (by omega : j+4 ≤ j+7))
  intro w
  let i : Realized t := ⟨_,w,rfl⟩
  have ha : Agrees t (r i) w := signature_eq.mp (hr i)
  have hf p : p ∈ u (r i) ↔ p ∈ s ∧ w ∉ blank p := by
    rw [show p ∈ u (r i) ↔ _ from Finset.mem_filter]
    exact and_congr_right fun hp => (he ⟨p,hp⟩ _ _ ha).not
  have hp : ∃ x, eval (Fin.append w x) (product (u (r i))) ≠ 0 := by
    apply product_exists
    intro p h
    simpa only [blank,mem_ofPred_eq,not_forall] using ((hf p).mp h).2
  obtain ⟨v,q,hq,h'⟩ := Axis.choose_good _ (product_le hs (hu _)) w hp
  exact ⟨(i,v,⟨q,by omega⟩),fun p h h' => by_contra (fun h'' => h' ((hf p).mpr ⟨h,h''⟩)),h'⟩

end Sheets

end
end SharpPeriods.Elementary
