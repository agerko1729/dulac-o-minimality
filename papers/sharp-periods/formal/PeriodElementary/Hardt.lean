module

public import PeriodElementary.Induction
public import PeriodElementary.Power
public import PeriodElementary.Realize

@[expose] public section

/-!
# Families of pairs over an arbitrary open or closed branch
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## The cost of a complete triangulation in the period hierarchy
-/

section Limits

open Cycles

variable {B : Budget} {j k n x y t : ℕ}

theorem thousands (B : Budget) : 1000*(B.dimension+1) ≤ room B := by
  have h : Height.Within (2^20+B.dimension) 0 (B.dimension+1) := Counts.start (by omega)
  exact ((Counts.start (by omega : 1000 ≤ 2^20+B.dimension)).mul h).up (by decide : 1 ≤ 8)

theorem exponent_bound (h : j ≤ room B) : room B ^ j ≤ Counts.upper 9 B.dimension := by
  have hk : Size.Fits B.dimension 8 (room B) := le_rfl
  have hj : Size.Fits B.dimension 8 j := h
  exact (hk.pow hj).widen (by decide : max 8 8+1 ≤ 9)

theorem majorant (h : j ≤ room B) (hn : B.dimension ≤ n) (hd : B.tests ≤ n) :
    height B j ≤ Counts.upper 10 n := by
  have he : Size.Fits n 9 (room B ^ j) := (exponent_bound h).trans (Counts.upper_mono _ hn)
  have hb : Size.Fits n 0 (2^20+B.dimension) := Nat.add_le_add_left hn _
  exact ((hb.add (Size.Fits.start hd)).pow he).widen (by decide : max (max 0 0+1) 9+1 ≤ 10)

theorem upper_at (h : Size.Fits n j x) (k : ℕ) :
    Size.Fits n (j+1+k) (Counts.upper k x) := by
  have hh := (Size.Fits.const n (x := 2^20) le_rfl).add h
  have hg : 2^20+x ≤ Counts.upper (j+1) n := hh.widen (by omega)
  exact Counts.append (k := j+1) ((levelZero_mono.iterate k) hg)

theorem stage (hj : j ≤ room B) (hn : Size.Fits n k B.dimension) (hd : Size.Fits n k B.tests) :
    Size.Fits n (k+11) (height B j) :=
  (majorant hj hn hd).trans (upper_at (show Size.Fits n k (Size.height n k) from le_rfl) 10)

theorem twice_power (hx : x ≤ 2*t) (hy : y ≤ t) : x^y ≤ levelZero t := by
  have h := SharpLN.Presentation.Arity.index_le_power (by decide : 2 ≤ 2) (2*t)
  calc
    x^y ≤ (2^(2*t))^y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2^(2*t))^t := Nat.pow_le_pow_right (by positivity) hy
    _ = 2^((2*t)*t) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by ring_nf; omega)

/-- A polynomial estimate at fixed dimension needs one elementary
step when the input bound exceeds the dimension threshold. -/
theorem single (h : j ≤ room B) (hn : Counts.upper 12 B.dimension ≤ t) (hd : B.tests ≤ t) :
    height B j ≤ levelZero t := by
  have hb := (Counts.initial 12 B.dimension).trans hn
  exact twice_power (by omega) (((exponent_bound h).trans (Counts.up (by decide : 9 ≤ 12))).trans hn)

end Limits

/-!
## Simultaneous Hardt triviality with polynomial growth in the input costs
-/

section Hardt

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open Transport SharpLN.Delineation

variable {a m j : ℕ} {N : Budget} {X : Type} [TopologicalSpace X] {I : Type} [Fintype I]
  {B : Bundle (RealSpace a) X} {W : Set (RealSpace a)} {F : Frame X m}
  {P : I → RealSpace a → Set X}

def slotDepth (j m : ℕ) := depth (j+7) m

theorem slotDepth_eq (j m : ℕ) : slotDepth j m = j+64*m+10 := by unfold slotDepth depth; omega

structure Labelled (F : Frame X m) (B : Bundle (RealSpace a) X) (P : I → RealSpace a → Set X)
    (W : Set (RealSpace a)) (N : Budget) (j : ℕ) where
  chart : Chart W m
  description : Description chart N j
  product : Trivialization F B chart
  relative : chart.Respects (F.image B.boundary)
  preserves : ∀ i, chart.Respects (F.image (P i))

theorem hardt_poly (hn : a+m ≤ N.dimension) (hI : Fits N j (Fintype.card I))
    (hB : Low N j (· ∈ F.incidence B.locus)) (hD : Low N j (· ∈ F.incidence B.boundary))
    (hP : ∀ i, Low N j (· ∈ F.incidence (P i))) :
    ∃ s : Finset (RPoly a), ListBound s (height N (slotDepth j m)) ∧
      ∀ W, W.Nonempty → Uniform s W → Nonempty (Labelled F B P W N (slotDepth j m)) := by
  let Q : Option (Option I) → RealSpace a → Set X
    | none => B.locus
    | some none => B.boundary
    | some (some i) => P i
  have hQ : ∀ i, Low N (j+6) (· ∈ F.image (Q i)) := by
    intro i
    apply packed_low _ hn
    rcases i with _ | (_ | i)
    · exact hB
    · exact hD
    · exact hP i
  have hc : Fits N (j+6) (Fintype.card (Option (Option I))) := by
    simp only [Fintype.card_option]
    have h := fits_add hI (Fits.const (x := 1) (by decide))
    exact (fits_add h (Fits.const (x := 1) (by decide))).widen (by omega)
  obtain ⟨s,hs,h⟩ := atlas_sets hn hc hQ
  refine ⟨s,hs,fun W hW hu => ?_⟩
  obtain ⟨C,⟨G⟩,he⟩ := h W hW hu
  obtain ⟨u,hu⟩ := hW
  exact ⟨⟨C,G,⟨⟨u,hu⟩,he none⟩,he (some none),fun i => he (some (some i))⟩⟩

def Labelled.original (L : Labelled F B P W N j) {t k : ℕ} (h : Size.Fits t k (height N j)) :
    Triangulating.Labelled F B P W t k :=
  ⟨L.chart,L.description.original h,L.product,L.relative,L.preserves⟩

theorem hardt {t : ℕ} (hn : Size.Fits t j (a+m)) (hI : Size.Fits t j (Fintype.card I))
    (hB : Triangulating.Low t j (· ∈ F.incidence B.locus)) (hD : Triangulating.Low t j (· ∈ F.incidence B.boundary))
    (hP : ∀ i, Triangulating.Low t j (· ∈ F.incidence (P i))) :
    ∃ s : Finset (RPoly a), ListBound s (Size.height t (j+100)) ∧
      ∀ W, W.Nonempty → Uniform s W → Nonempty (Triangulating.Labelled F B P W t (j+100)) := by
  let b : Budget := ⟨a+m,Size.height t j⟩
  have hv : Fits b 0 (Size.height t j) := Fits.start le_rfl
  obtain ⟨s,hs,he⟩ := hardt_poly (N := b) (show a+m ≤ b.dimension from le_rfl)
    (hv.down hI) (Low.of_signs hB hv) (Low.of_signs hD hv) (fun i => Low.of_signs (hP i) hv)
  have hr : slotDepth 0 m ≤ room b := by
    have hh := thousands b
    change 1000*(a+m+1) ≤ room b at hh
    rw [slotDepth_eq]; omega
  have hg : Size.Fits t (j+100) (height b (slotDepth 0 m)) := (stage hr hn le_rfl).widen (by omega)
  exact ⟨s,hs.mono hg,fun W hW hu => (he W hW hu).map (fun L => L.original hg)⟩

end Hardt

/-!
## Families of pairs over an arbitrary open or closed branch
-/

section Models

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open Transport SharpLN.Delineation

variable {a m N : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {U : Set (RealSpace a)} {F : Frame X m}

def Models (F : Frame X m) (B : Bundle (RealSpace a) X) (U : Set (RealSpace a)) (N : ℕ) : Prop :=
  ∃ s : Finset (RPoly a), ListBound s (Counts.upper 200 N) ∧
    ∀ t ∈ U, let W := region s (signature s t)
      W ⊆ U ∧ ∃ T : Triangulation B W, T.vertices ≤ Counts.upper 200 N ∧ T.product.Joint ∧
        ∃ R : T.Realization m (Counts.upper 200 N), R.coordinates = F.map

theorem models (h : a+m ≤ N) (hB : Signs (F.incidence B.locus) N)
    (hD : Signs (F.incidence B.boundary) N) (hU : Signs U N)
    (hc : ∀ t ∈ U, IsClosed {x : B.space t | x.val ∈ B.boundary t}) : Models F B U N := by
  have hn := Size.Fits.start h
  let k := 191
  have hk : 0+100 ≤ k := by decide
  let P : Empty → RealSpace a → Set X := Empty.elim
  have hI : Size.Fits N 0 (Fintype.card Empty) := Size.Fits.start (by simp)
  obtain ⟨s,hs,hm⟩ := hardt (P := P) hn hI (Triangulating.Low.of_signs hB (Size.Fits.start le_rfl))
    (Triangulating.Low.of_signs hD (Size.Fits.start le_rfl)) (fun i => i.elim)
  obtain ⟨u,hu,hu'⟩ := hU
  let q := fun b : Bool => if b then s else u
  have hq : ∀ b, ListBound (q b) (Size.height N k) := by
    rintro (_|_)
    · exact hu'.mono ((Size.Fits.start (show N ≤ N from le_rfl)).widen (Nat.zero_le _))
    · exact hs.mono ((Triangulating.fits_height _ _).widen hk)
  obtain ⟨p,hp,he⟩ := Triangulating.collect q hq (by
    rw [Fintype.card_bool]
    exact (Size.Fits.two _).widen (Nat.zero_le _))
  refine ⟨p,hp.mono ((Triangulating.fits_height _ _).widen (by decide : k+1 ≤ 200)),fun t ht => ?_⟩
  let W := region p (signature p t)
  have hw : t ∈ W := rfl
  have hy := region_uniform p (signature p t)
  have hs' : W ⊆ U := (hy.mono (he false)).subset hu hw ht
  obtain ⟨L⟩ := hm W ⟨t,hw⟩ (hy.mono (he true))
  let H := hc _ (hs' L.product.point.2)
  let T := L.product.triangulation L.relative H
  have hsmall : 0+100 ≤ 192 := by decide
  let G := L.description.widen hsmall
  refine ⟨hs',T,G.size.widen (by decide : 192 ≤ 200),L.product.triangulation_joint _ _,?_⟩
  exact ⟨L.product.realization G (region_cost hp _) (hn.widen (Nat.zero_le _)) L.relative H,rfl⟩

/-- The point chosen to parametrize all faces may be the selected
slot itself. No semialgebraic guard on the choice of slots is required. -/
theorem slot_models (h : a+m ≤ N) (hB : Signs (F.incidence B.locus) N)
    (hD : Signs (F.incidence B.boundary) N) :
    ∃ s : Finset (RPoly a), ListBound s (Counts.upper 200 N) ∧
      ∀ t, IsClosed {x : B.space t | x.val ∈ B.boundary t} →
        let W := region s (signature s t)
        ∃ T : Triangulation B W, T.vertices ≤ Counts.upper 200 N ∧ T.product.Joint ∧
          ∃ R : T.Realization m (Counts.upper 200 N), R.coordinates = F.map := by
  let P : Empty → RealSpace a → Set X := Empty.elim
  have hn := Size.Fits.start h
  have hI : Size.Fits N 0 (Fintype.card Empty) := Size.Fits.start (by simp)
  obtain ⟨s,hs,hm⟩ := hardt (P := P) hn hI (Triangulating.Low.of_signs hB (Size.Fits.start le_rfl))
    (Triangulating.Low.of_signs hD (Size.Fits.start le_rfl)) (fun i => i.elim)
  refine ⟨s,hs.mono (Counts.up (by decide : 0+100 ≤ 200)),fun t ht => ?_⟩
  let W := region s (signature s t)
  obtain ⟨L⟩ := hm W ⟨t,rfl⟩ (region_uniform s _)
  let U : Trivialization F B L.chart := ⟨⟨t,rfl⟩,L.product.domain⟩
  let G := L.description.widen (by decide : 0+100 ≤ 192)
  refine ⟨U.triangulation L.relative ht,G.size.widen (by decide : 192 ≤ 200),
    U.triangulation_joint _ _,?_⟩
  exact ⟨U.realization G ((region_cost hs _).widen (by decide : 0+100 ≤ 192))
    (hn.widen (Nat.zero_le _)) L.relative ht,rfl⟩

end Models

end
end SharpPeriods.Elementary
