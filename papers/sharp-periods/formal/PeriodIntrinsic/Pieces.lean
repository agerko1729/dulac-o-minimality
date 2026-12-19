module

public import PeriodIntrinsic.Density

@[expose] public section

/-!
# Use one chart for each point of an integrating simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating

open Volumes hiding Fits
open Cycles.Size (Fits height)

namespace Atlas

variable {a n m N j : ℕ} (A : Atlas a n m) (S : Set (RealSpace (a+n)))
  (g : RealSpace (a+n) → RealSpace m)

def first (z : RealSpace (a+n)) (i : Fin A.count) : Prop :=
  z ∈ (A.chart i).domain S g ∧ ∀ j, z ∈ (A.chart j).domain S g → i ≤ j

def region (t : RealSpace a) := {x | ∃ i, A.first S g (Fin.append t x) i}

def scalar (L : ℂ →L[ℝ] ℝ) (t : RealSpace a) (x : RealSpace n) : ℝ := by
  classical
  exact if h : x ∈ A.region S g t then (A.chart h.choose).piece S g L t x else 0

theorem first_exists {z : RealSpace (a+n)} (h : ∃ i, z ∈ (A.chart i).domain S g) : ∃ i, A.first S g z i := by
  classical
  let s := Finset.univ.filter (fun i => z ∈ (A.chart i).domain S g)
  have hs : s.Nonempty := by obtain ⟨i,hi⟩ := h; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨s.min' hs,(Finset.mem_filter.mp (s.min'_mem hs)).2,
    fun _ hj => s.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

theorem scalar_eq {t : RealSpace a} {x : RealSpace n} {i : Fin A.count} (L : ℂ →L[ℝ] ℝ)
    (hi : A.first S g (Fin.append t x) i) : A.scalar S g L t x = (A.chart i).piece S g L t x := by
  have h : x ∈ A.region S g t := ⟨i,hi⟩
  have he : h.choose = i := le_antisymm (h.choose_spec.2 _ hi.1) (hi.2 _ h.choose_spec.1)
  simp only [scalar,dite_eq_left h,he]

theorem graph_iff (L : ℂ →L[ℝ] ℝ) (z : RealSpace (a+(n+1))) :
    z ∈ familyGraph (A.region S g) (A.scalar S g L) ↔
      ∃ i, A.first S g (Fin.append (initial z) (Fin.init (suffix z))) i ∧
        z ∈ familyGraph (fun t => {x | Fin.append t x ∈ (A.chart i).domain S g}) ((A.chart i).piece S g L) := by
  exact ⟨fun ⟨⟨i,hi⟩,he⟩ => ⟨i,hi,hi.1,he.trans (A.scalar_eq S g L hi)⟩,
    fun ⟨i,hi,_,he⟩ => ⟨⟨i,hi⟩,he.trans (A.scalar_eq S g L hi).symm⟩⟩

structure Bounded (A : Atlas a n m) (N j : ℕ) : Prop where
  count : Fits N j A.count
  width : ∀ i, Fits N j (A.chart i).width
  graph : ∀ i, Low N j (· ∈ mapGraph (A.chart i).source (A.chart i).map)

variable {A S g}

theorem Bounded.widen {k : ℕ} (h : A.Bounded N j) (hk : j ≤ k) : A.Bounded N k :=
  ⟨h.count.widen hk,fun i => (h.width i).widen hk,fun i => (h.graph i).widen hk⟩

theorem Bounded.first_low (h : A.Bounded N j) (hg : Low N j (· ∈ mapGraph S g))
    (ha : Fits N j a) (hn : Fits N j n) (hm : Fits N j m) (i : Fin A.count) :
    Low N (j+12) (fun z => A.first S g z i) := by
  have hd k := (A.chart k).domain_low hg (h.graph k) ha hn hm (h.width k)
  have hc : Fits N (j+10) (Fintype.card (Fin A.count)) := by
    rw [Fintype.card_fin]
    exact h.count.widen (by omega)
  exact ((hd i).widen (by omega : j+9 ≤ j+11)).both
    (Low.all hc (fun k => (hd k).implies (Low.always (i ≤ k))))

theorem Bounded.density (h : A.Bounded N j) (hg : Low N j (· ∈ mapGraph S g))
    (ha : Fits N j a) (hn : Fits N j n) (hm : Fits N j m) (L : ℂ →L[ℝ] ℝ) :
    Low N (j+42) (· ∈ familyGraph (A.region S g) (A.scalar S g L)) := by
  have hc : Fits N (j+41) (Fintype.card (Fin A.count)) := by
    rw [Fintype.card_fin]
    exact h.count.widen (by omega)
  have hi : Copy (fun z : RealSpace (a+(n+1)) => Fin.append (initial z) (Fin.init (suffix z))) :=
    (Copy.left a (n+1)).append ((Copy.left n 1).comp (Copy.right a (n+1)))
  have hg' i := (h.first_low hg ha hn hm i).copy hi
  have hz i := (A.chart i).piece_low hg (h.graph i) ha hn hm (h.width i) L
  exact (Low.any hc (fun i => ((hg' i).widen (by omega : j+12 ≤ j+40)).both (hz i))).iff
    (fun z => (A.graph_iff S g L z).symm)

end Atlas

end SharpPeriods.Intrinsic
