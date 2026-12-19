module

public import PeriodIntrinsic.Encoding

@[expose] public section

/-!
# Separate graph descriptions for the coordinates and coefficients
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a n m N j k l : ℕ}

/-- The description need only specify a function on Q. -/
def Describes (N j : ℕ) (Q : Set (RealSpace k)) (f : RealSpace k → RealSpace l) : Prop :=
  ∃ S : Set (RealSpace (k+l)), Low N j (· ∈ S) ∧ ∀ x ∈ Q, ∀ y, Fin.append x y ∈ S ↔ y = f x

namespace Describes

variable {Q S : Set (RealSpace k)} {f : RealSpace k → RealSpace l}

theorem of_graph (h : Low N j (· ∈ mapGraph S f)) (hs : Q ⊆ S) : Describes N j Q f :=
  ⟨_,h,fun _ hx _ => mem_mapGraph.trans (and_iff_right (hs hx))⟩

theorem of_tree (h : TemplateBound (mapGraph S f) N) (hs : Q ⊆ S) : Describes N 2 Q f :=
  of_graph (Forms.signs_tree h) hs

theorem widen {i : ℕ} (h : Describes N j Q f) (hj : j ≤ i) : Describes N i Q f := by
  obtain ⟨S,hS,he⟩ := h
  exact ⟨S,hS.widen hj,he⟩

end Describes

namespace ListChart

variable (A : ListChart a n m)

structure Described (N j : ℕ) : Prop where
  coordinates : Fits N j A.coordinates
  terms : Fits N j A.terms
  source : Low N j (· ∈ A.source)
  coord : Describes N j A.source A.coord
  coeff : Describes N j (mapGraph A.source A.coord) A.coeff

theorem graph_low (h : A.Described N j) : Low N (j+2) (· ∈ mapGraph A.source A.full) := by
  obtain ⟨P,hP,hp⟩ := h.coord
  obtain ⟨Q,hQ,hq⟩ := h.coeff
  let r := a+m
  let v := A.coordinates
  let t := A.terms
  have hx := Copy.left r (v+t)
  have hw := Copy.right r (v+t)
  have hy := (Copy.left v t).comp hw
  have hz := (Copy.right v t).comp hw
  let p := hx.append hy
  have H := ((h.source.copy hx).both (hP.copy p)).both ((hQ.copy (p.append hz)).widen (Nat.le_succ _))
  apply H.iff
  intro u
  let x := initial u
  let y := initial (suffix u)
  let z := suffix (suffix u)
  change ((x ∈ A.source ∧ Fin.append x y ∈ P) ∧ Fin.append (Fin.append x y) z ∈ Q) ↔
    x ∈ A.source ∧ suffix u = A.full x
  have he : Fin.append y z = suffix u := append_split _
  constructor
  · rintro ⟨⟨hi,hy'⟩,hz'⟩
    have hv := (hp _ hi _).mp hy'
    have ht := (hq _ (mem_mapGraph.mpr ⟨hi,hv⟩) _).mp hz'
    exact ⟨hi,by rw [← he,ht,hv]; rfl⟩
  · rintro ⟨hi,hu⟩
    have hv : y = A.coord x := by simp only [y,hu,full,initial_append]
    have ht : z = A.coeff (Fin.append x y) := by simp only [z,hu,full,suffix_append,hv]
    exact ⟨⟨hi,(hp _ hi _).mpr hv⟩,(hq _ (mem_mapGraph.mpr ⟨hi,hv⟩) _).mpr ht⟩

def atlas {c : ℕ} (v : Fin c → ListChart a n m) : Atlas a n m :=
  ⟨c,fun i => (v i).chart⟩

theorem bounded {c : ℕ} {v : Fin c → ListChart a n m} (hc : Fits N j c) (h : ∀ i, (v i).Described N j) :
    (atlas v).Bounded N (j+2) :=
  ⟨hc.widen (by omega),fun i => ((h i).coordinates.add (h i).terms).widen (by omega),
    fun i => (v i).graph_low (h i)⟩

end ListChart

end SharpPeriods.Intrinsic
