module

public import PeriodElementary.Sheets
public import PeriodElementary.Sparse

@[expose] public section

/-!
# A polynomial estimate by induction on the fiber dimension
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Prism interpolation with four additional affine parameters
-/

section Between

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open SharpLN.Delineation

variable {a m d j n : ℕ} {N : Budget} {s : Finset (RPoly (a+(m+1)))} (c : Sheet m s d)

theorem Low.between {a b c d u v : RealSpace n → ℝ} (ha : Rep a 1) (hb : Rep b 1)
    (hc : Rep c 1) (hd : Rep d 1) (hu : Rep u 1) (hv : Rep v 1) (N : Budget) (j : ℕ) :
    Low N (j+3) (fun z => Triangulating.between (a z) (b z) (c z) (d z) (u z) (v z)) := by
  have ho : Fits N j 1 := one_le_height _ _
  have h₂ := (Fits.two N).widen (Nat.zero_le j)
  have hl := (Low.le ha hu ho).both (Low.le hu hb ho)
  have hr := (Low.le hc hv ho).both (Low.le hv hd ho)
  have he := Low.eq ((hu.sub ha).mul (hd.sub hc)) ((hv.sub hc).mul (hb.sub ha)) h₂
  exact (hl.widen (Nat.le_succ _)).both (hr.both he)

theorem band_cost (hs : ListBound s d) (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d)
    (i : ℕ) {g : RealSpace n → RealSpace (a+m)} {p q u v : RealSpace n → ℝ}
    (hg : PolyMap g 1) (hp : Rep p 1) (hq : Rep q 1) (hu : Rep u 1) (hv : Rep v 1) :
    Low N (j+30) (fun z => ∃ h : g z ∈ c.base, between (p z) (q z)
      (c.heights.val i ⟨_,h⟩) (c.heights.val (i+1) ⟨_,h⟩) (u z) (v z)) := by
  let P (x : RealSpace ((a+m)+4)) (t w : ℝ) := between (suffix x 0) (suffix x 1) t w (suffix x 2) (suffix x 3)
  have hr (l : Fin 4) := Rep.coordinate ((Copy.right (a+m) 4).comp (Copy.left ((a+m)+4) 2)) l
  have ht (l : Fin 2) := Rep.coordinate (Copy.right ((a+m)+4) 2) l
  have hh := Low.between (hr 0) (hr 1) (ht 0) (ht 1) (hr 2) (hr 3) N j
  have hb := sheet_pair c hs hn hd ((Copy.left (a+m) 4).poly le_rfl) (by omega) i (i+1) (P := P) (hh.widen (by omega))
  have hf : PolyMap (fun z => ![p z,q z,u z,v z]) 1 := by
    apply Tests.of_rep
    intro k
    fin_cases k
    · exact hp
    · exact hq
    · exact hu
    · exact hv
  have h := hb.linear (hg.append hf)
  simp only [initial_append,P,suffix_append] at h
  exact h

variable {W : Set (RealSpace a)} {C : Chart W m} {c} (E : Extension C c)

theorem height_cost (hs : ListBound s d) (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d)
    {t : RealSpace n → RealSpace a}
    {x : RealSpace n → Vector (Node (Face C.V) c.order)} {y : RealSpace n → RealSpace (m+1)}
    (ht : PolyMap t 1) (hx : ∀ i, Rep (fun z => x z i) 1) (hy : PolyMap y 1) :
    Low N (j+31) (fun z => E.checkHeight (t z) (x z) (y z)) := by
  have hg := ht.append (c.axis.low_linear hy)
  have he (i) : Rep (fun z => E.heights.guide E.point C.down (x z) i) 1 := average_linear (row_linear hx) _
  have h₀ := average_linear hx (E.heights.samples E.point C.down).level
  have h (i : Fin (c.order+1)) := band_cost c hs hn hd i hg (he i) (he (i+1)) h₀ (c.axis.high_linear hy)
  have hc : Fits N (j+30) (Fintype.card (Fin (c.order+1))) := by
    rw [Fintype.card_fin]
    exact (fits_add ((fits_mul hd hd).down c.order_le) (Fits.const (x := 1) (by decide))).widen (by omega)
  refine (Low.any hc h).iff (fun _ => ?_)
  exact ⟨fun ⟨i,hx,h⟩ => ⟨hx,i,by have := i.isLt; omega,h⟩,fun ⟨hx,i,hi,h⟩ => ⟨⟨i,by omega⟩,hx,h⟩⟩

end Between

/-!
## Elementary estimate for one added fiber coordinate
-/

section Up

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open SharpLN.Delineation

variable {a m d j n : ℕ} {N : Budget} {s : Finset (RPoly (a+(m+1)))} {c : Sheet m s d}
    {W : Set (RealSpace a)} {C : Chart W m} (E : Extension C c) (G : Description C N j)

def upper_description (hs : ListBound s d) (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d) :
    Description (trim E.upper) N (j+33) where
  sparse := upper_sparse E G.sparse
  size := (upper_fits E G.sparse hn hd G.size).widen (by omega)
  test t x y := E.check G.base t (expand x) y
  computes u x y := E.computes G.base u (expand x) y
  cost := by
    intro n t x y ht hx hy
    have hv := upper_fits E G.sparse hn hd G.size
    have h₁ := support_low hx (trim E.upper).sub (saturated_downward (trim E.upper).down) hv
    have hw : ∀ i : Node (Face C.V) c.order, Rep (fun z => expand (x z) i) 1 := expand.poly hx
    have h₂ := G.cost ht (blend_linear (row_linear hw)) (c.axis.low_linear hy)
    have h₃ := height_cost E hs hn hd ht hw hy
    exact (h₁.widen (by omega : j+3+3 ≤ j+32)).both ((h₂.widen (by omega : j ≤ j+31)).both h₃)

end Up

/-!
## A polynomial estimate by induction on the fiber dimension
-/

section Atlas

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open SharpLN.Delineation

variable {a m d j : ℕ} {N : Budget}

def Atlas (m : ℕ) {a : ℕ} (s : Finset (RPoly (a+m))) (N : Budget) (j : ℕ) : Prop :=
  ∃ t : Finset (RPoly a), ListBound t (height N j) ∧ ∀ W, W.Nonempty → Uniform t W →
    ∃ C : Chart W m, Nonempty (Description C N j) ∧ ∀ p ∈ s, C.Respects (strictTest p)

def depth (j m : ℕ) := j + 64*m + 3

theorem atlas_zero {s : Finset (RPoly (a+0))} (hs : ListBound s (height N j)) :
    Atlas 0 s N (depth j 0) := by
  refine ⟨s,hs.mono ((fits_height _ _).widen (by unfold depth; omega)),fun W _ h => ?_⟩
  refine ⟨Chart.point W,⟨point_description W N j⟩,fun p hp x y _ => ?_⟩
  rw [Chart.point_total,Chart.point_total]
  exact h _ x.1.2 _ y.1.2 p hp

theorem atlas_step {s : Finset (RPoly (a+(m+1)))} (hs : ListBound s d)
    (hn : a+(m+1) ≤ N.dimension) (hd : Fits N j d)
    (lower : ∀ t : Finset (RPoly (a+m)), ListBound t (height N (j+31)) → Atlas m t N (depth (j+31) m)) :
    Atlas (m+1) s N (depth j (m+1)) := by
  let k := depth (j+31) m
  have ge : j+31 ≤ k := by unfold k depth; omega
  have eqn : k+33 = depth j (m+1) := by unfold k depth; omega
  obtain ⟨I,hI,f,hc,choose_c⟩ := choices hs hn hd
  obtain ⟨guard,hg,he⟩ := common (fun i : I => valid_cost (f i) hs hn hd) (hc.widen (by omega))
  have good : ∀ c : I, ∃ t, ListBound t (height N k) ∧ ∀ W : Set (RealSpace a),
      W.Nonempty → Uniform t W → ∃ C : Chart W m, Nonempty (Description C N k) ∧
        ∀ e, C.Respects ((f c).signRegion e) := by
    intro c
    obtain ⟨q,hq,hq'⟩ := common (sign_cost (f c) hs hn hd) ((label_count (f c) hs hd).widen (by omega))
    obtain ⟨t,ht,hT⟩ := lower q hq
    refine ⟨t,ht,fun W hW h' => ?_⟩
    obtain ⟨C,hC,hp⟩ := hT W hW h'
    exact ⟨C,hC,fun e => C.respect hp (hq' e)⟩
  choose t ht hC using good
  let tables : Option I → Finset (RPoly a) := fun i => i.elim guard t
  have hq : ∀ i, ListBound (tables i) (height N k) := by
    rintro (_|i)
    · exact hg.mono ((fits_height _ _).widen (by omega))
    · exact ht i
  have hw : Fits N k (Fintype.card (Option I)) := by
    rw [Fintype.card_option]
    exact (fits_add hc (Fits.const (x := 1) (by decide))).widen (by omega)
  obtain ⟨p,hp,htp⟩ := collect tables hq hw
  rw [← eqn]
  refine ⟨p,hp.mono ((fits_height _ _).widen (by omega)),fun W hW hu => ?_⟩
  obtain ⟨w,hw'⟩ := hW
  obtain ⟨c,hv⟩ := choose_c w
  have hG := (hu.mono (htp none)).subset (he c) hw' hv
  obtain ⟨C,⟨G⟩,h'⟩ := hC c W ⟨w,hw'⟩ (hu.mono (htp (some c)))
  let E : Extension C (f c) := ⟨⟨w,hw'⟩,hG,h'⟩
  exact ⟨trim E.upper,⟨upper_description E G hs hn (hd.widen (by omega))⟩,
    fun p hp => trim_respects E.upper (E.respects p hp)⟩

theorem atlas {s : Finset (RPoly (a+m))} (hn : a+m ≤ N.dimension) (hs : ListBound s (height N j)) :
    Atlas m s N (depth j m) := by
  induction m generalizing j with
  | zero => exact atlas_zero hs
  | succ m ih =>
    refine atlas_step hs hn (fits_height N j) (fun t ht => ih ?_ ht)
    omega

/-- The tests can also be given separately as arbitrary
semialgebraic subsets of the family. -/
theorem atlas_sets {I : Type} [Fintype I] {Q : I → Set (RealSpace (a+m))}
    (hn : a+m ≤ N.dimension) (hI : Fits N j (Fintype.card I)) (hQ : ∀ i, Low N j (· ∈ Q i)) :
    ∃ t : Finset (RPoly a), ListBound t (height N (depth (j+1) m)) ∧
      ∀ W, W.Nonempty → Uniform t W → ∃ C : Chart W m,
        Nonempty (Description C N (depth (j+1) m)) ∧ ∀ i, C.Respects (Q i) := by
  obtain ⟨s,hs,he⟩ := common hQ hI
  obtain ⟨t,ht,h⟩ := atlas hn hs
  refine ⟨t,ht,fun W hW hu => ?_⟩
  obtain ⟨C,hC,h'⟩ := h W hW hu
  exact ⟨C,hC,fun i => C.respect h' (he i)⟩

end Atlas

end
end SharpPeriods.Elementary
