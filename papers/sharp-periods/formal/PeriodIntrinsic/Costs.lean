module

public import PeriodIntrinsic.Family
public import PeriodIntrinsic.Pieces
public import PeriodForms.Rational

@[expose] public section

/-!
# Geometric costs independent of the parameter map and the transported class
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Transport.Flags Chains Counts

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a b m N j r : ℕ} {X : Type} [TopologicalSpace X] {W : Set (RealSpace a)}

namespace Sections

variable (A : Sections a X)

structure Bounded (N j : ℕ) : Prop where
  size : Fits N j (a+A.ambient)
  degree : Fits N j A.dimension
  locus : Low N j (· ∈ A.frame.incidence A.bundle.locus)
  boundary : Low N j (· ∈ A.frame.incidence A.bundle.boundary)
  top : A.top.Bounded N j
  lower : A.dimension ≠ 0 → A.lower.Bounded N j

theorem Bounded.semi {A : Sections a X} (h : A.Bounded N j) : A.Semi :=
  ⟨⟨_,h.locus,h.boundary⟩⟩

theorem Bounded.widen {A : Sections a X} (h : A.Bounded N j) {l : ℕ} (hl : j ≤ l) :
    A.Bounded N l :=
  ⟨h.size.widen hl,h.degree.widen hl,h.locus.widen hl,h.boundary.widen hl,h.top.widen hl,
    fun hn => (h.lower hn).widen hl⟩

end Sections

theorem count_bound {B : Bundle (RealSpace a) X} (T : Triangulation B W)
    {n : ℕ} (hn : Fits N j n) (hv : Fits N j T.vertices) : Fits N (j+6) (T.count n) := by
  let d := height N j
  have hv' : T.vertices ≤ d := hv
  have hn' : n ≤ d := hn
  have h : 2*(2^T.vertices+1)^(n+1) ≤ 2*(2^d+1)^(d+1) := by
    gcongr
    exact Nat.le_add_left _ _
  have hb : T.count n ≤ faceSize d := (T.count_le _).trans (h.trans (by unfold faceSize; omega))
  exact hb.trans (Elementary.face_within (fits_height N j))

end SharpPeriods.Intrinsic
