module

public import PeriodElementary.Hardt

@[expose] public section

/-!
# Simultaneous quantitative triviality and period bounds
-/

namespace SharpPeriods.Elementary

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A guard on the slots with closedness at the chosen point only
-/

section Guarded

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open Transport SharpLN.Delineation

variable {a m N : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {U : Set (RealSpace a)} {F : Frame X m}

theorem guarded_models (h : a+m ≤ N) (hB : Signs (F.incidence B.locus) N)
    (hD : Signs (F.incidence B.boundary) N) (hU : Signs U N) :
    ∃ s : Finset (RPoly a), ListBound s (Counts.upper 200 N) ∧
      ∀ t ∈ U, IsClosed {x : B.space t | x.val ∈ B.boundary t} → let W := region s (signature s t)
        W ⊆ U ∧ ∃ T : Triangulation B W, T.vertices ≤ Counts.upper 200 N ∧ T.product.Joint ∧
          ∃ R : T.Realization m (Counts.upper 200 N), R.coordinates = F.map := by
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
  refine ⟨p,hp.mono ((Triangulating.fits_height _ _).widen (by decide : k+1 ≤ 200)),fun t ht hc => ?_⟩
  let W := region p (signature p t)
  have hw : t ∈ W := rfl
  have hy := region_uniform p (signature p t)
  have hs' : W ⊆ U := (hy.mono (he false)).subset hu hw ht
  obtain ⟨L⟩ := hm W ⟨t,hw⟩ (hy.mono (he true))
  let A : Trivialization F B L.chart := ⟨⟨t,hw⟩,L.product.domain⟩
  let G := L.description.widen (by decide : 0+100 ≤ 192)
  refine ⟨hs',A.triangulation L.relative hc,G.size.widen (by decide : 192 ≤ 200),
    A.triangulation_joint _ _,?_⟩
  exact ⟨A.realization G (region_cost hp _) (hn.widen (Nat.zero_le _)) L.relative hc,rfl⟩

end Guarded

/-!
## The cost of periods on an elementary triangulation
-/

section Chain

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

variable {a b m r n j x y : ℕ}

theorem face_within (h : Size.Fits n j x) : Size.Fits n (j+6) (faceSize x) := by
  have ho := Size.Fits.one n
  have ht := Size.Fits.two n
  have hp := ((ht.pow h).add ho).pow (h.add ho)
  exact (((ht.mul hp).add (ht.mul h)).add ho).widen (by omega)

theorem simplex_within (k : ℕ) (h : Size.Fits n j x) :
    Size.Fits n (j+k+38) (simplexCost (Counts.upper k) x) := by
  have hu := upper_at (upper_at h 34) k
  exact ((hu.add h).add (Size.Fits.two n)).widen (by omega)

theorem chain_within (k : ℕ) (h : Size.Fits n j x) :
    Size.Fits n (j+k+40) (chainCost (Counts.upper k) x) := by
  have hs := simplex_within k h
  have hc := Size.Fits.const n (x := 3) (by decide)
  exact ((((Size.Fits.two n).mul h).add hc).mul (hs.add hc)).widen (by omega)

theorem bound (n : ℕ) :
    chainCost (Counts.upper 252) (faceSize (Counts.upper 200 n)) ≤ Counts.upper 498 n := by
  have hs : Size.Fits n 200 (Counts.upper 200 n) := le_rfl
  exact (chain_within 252 (face_within hs)).widen (by decide : 200+6+252+40 ≤ 498)

theorem price_enlarge {Z : Branch b a m n r} (h : Z.Price x) (he : x ≤ y) : Z.Price y := by
  apply h.enlarge he
  gcongr

end Chain

/-!
## The stated format for transported periods of embedded pairs
-/

section Periods

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits

attribute [local irreducible] Counts.upper levelZero

variable {b a m N r : ℕ}

def withSlots (Z : Branch b a m N r) (s : Finset (RPoly a))
    (h : SharpLN.Delineation.ListBound s (Counts.upper 200 N)) : Branch b a m (Counts.upper 200 N) r :=
  { Z with slots := s, subdivision := h, dimension := Z.dimension.trans (Counts.ascend 200 N) }

theorem triangulated {Z : Branch b a m N r} (h : Embedded Z) :
    ∃ (s : Finset (RPoly a)) (hs : SharpLN.Delineation.ListBound s (Counts.upper 200 N)),
      Cycles.Triangulated (withSlots Z s hs) := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨s,hs,h⟩ := models A.size A.locus A.boundary A.guard A.closed
  refine ⟨s,hs,fun y hy => ?_⟩
  let W := region s (signature s (suffix y))
  obtain ⟨hW,T,hv,_,R,hR⟩ := h _ (hA y hy)
  refine ⟨W,?_,⟨A.onChart hW (Counts.ascend 200 N) T hv R hR⟩⟩
  intro z hz
  apply signature_eq.mpr
  exact fun p hp => (hz.2.2 p hp).1.symm

theorem price {Z : Branch b a m N r} (h : Embedded Z)
    (hP : IntegralBound (Counts.upper 252)) : Z.Price (Counts.upper 498 N) := by
  obtain ⟨_,_,h'⟩ := triangulated h
  have hz := h'.price hP
  change Z.Price (chainCost (Counts.upper 252) (faceSize (Counts.upper 200 N))) at hz
  exact price_enlarge hz (bound N)

theorem periods_of (hP : IntegralBound (Counts.upper 252)) {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper 498 n ≤ K n) : Conclusion Embedded K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ h => price_enlarge (price h hP) (hk N))
  exact (by omega : N+1 ≤ 2^20+N) |>.trans ((Counts.initial 498 N).trans (hk N))

theorem periods_bound (hP : IntegralBound (Counts.upper 252)) : Conclusion Embedded (Counts.upper 498) :=
  periods_of hP (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods_small (hP : IntegralBound (Counts.upper 252)) : Conclusion Embedded (Counts.upper 1000) :=
  periods_of hP (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => Counts.up (by decide))

theorem periods (hP : IntegralBound (Counts.upper 252)) : Conclusion Embedded periodFormat :=
  periods_of hP periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 498 ≤ 2^20+n))

end Periods

/-!
## Simultaneous quantitative triviality and period bounds
-/

section Claims

open SharpLN.LN Boxes Cycles Triangulating
open Volumes hiding Fits
open Cycles.Transport.Flags Cycles.Chains
open scoped Classical
open Transport SharpLN.Delineation

def HardtClaims : Prop :=
  ∀ (a m : ℕ) (N : Budget) (X : Type) (_ : TopologicalSpace X) (I : Type) (_ : Fintype I)
    (F : Frame X m) (B : Bundle (RealSpace a) X) (P : I → RealSpace a → Set X),
    a+m ≤ N.dimension → Fintype.card I ≤ N.tests → Signs (F.incidence B.locus) N.tests →
    Signs (F.incidence B.boundary) N.tests → (∀ i, Signs (F.incidence (P i)) N.tests) →
    let j := slotDepth 0 m
    ∃ s : Finset (RPoly a), ListBound s (height N j) ∧ Fits N (j+2) (Fintype.card (Realized s)) ∧
      ∀ u, (Triangulating.region s u).Nonempty → ∃ L : Labelled F B P (Triangulating.region s u) N j,
        Sparse L.product.model (m+1) ∧ ∃ e : ↥(Triangulating.region s u) × L.product.model ≃ₜ B.total (Triangulating.region s u),
          (∀ z, (e z).val.1 = z.1.val ∧
            F.map (e z).val.2 = L.product.realize (Fin.append z.1.val z.2.val) ∧
            (z.2.val ∈ unionFaces L.product.relative ↔ (e z).val.2 ∈ B.boundary z.1.val) ∧
            ∀ i, (z.2.val ∈ unionFaces (L.product.parts (P i)) ↔ (e z).val.2 ∈ P i z.1.val)) ∧
          Signs (mapGraph (box (Triangulating.region s u) L.product.model) L.product.realize) (height N (j+11))

theorem hardt_verified : HardtClaims := by
  intro a m N X _ I _ F B P hn hI hB hD hP j
  obtain ⟨s,hs,h⟩ := hardt_poly hn (Fits.start hI) (Low.of_signs hB (Fits.start le_rfl))
    (Low.of_signs hD (Fits.start le_rfl)) (fun i => Low.of_signs (hP i) (Fits.start le_rfl))
  refine ⟨s,hs,realized_card hs (by omega),fun u hu => ?_⟩
  obtain ⟨L⟩ := h (Triangulating.region s u) hu (region_uniform s u)
  refine ⟨L,model_sparse L.description L.product,L.product.homeo,fun z => ?_,
    graph L.description L.product (region_low hs u) hn⟩
  exact ⟨rfl,(L.product.realize_eq z.1 z.2).symm,L.product.preserves L.relative z.1 z.2,
    fun i => L.product.labels (P i) (L.preserves i) z⟩

theorem slot_room (N : Budget) (m : ℕ) (hm : m ≤ N.dimension) : slotDepth 0 m+11 ≤ room N := by
  have h := thousands N
  rw [slotDepth_eq]
  omega

def Claims : Prop :=
  HardtClaims ∧
  (∀ (N : Budget) (m s : ℕ), m ≤ N.dimension → N.tests ≤ s →
    (N.dimension ≤ s → height N (slotDepth 0 m+11) ≤ Counts.upper 10 s) ∧
      (Counts.upper 12 N.dimension ≤ s → height N (slotDepth 0 m+11) ≤ levelZero s)) ∧
  (IntegralBound (Counts.upper 252) →
    Conclusion Embedded (Counts.upper 498) ∧ Conclusion Embedded periodFormat)

theorem verified : Claims :=
  ⟨hardt_verified,fun N m _ hm hd => ⟨fun h => majorant (slot_room N m hm) h hd,
    fun h => single (slot_room N m hm) h hd⟩,fun h => ⟨periods_bound h,periods h⟩⟩

end Claims

end
end SharpPeriods.Elementary
