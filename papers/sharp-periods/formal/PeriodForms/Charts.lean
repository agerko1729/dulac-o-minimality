module

public import PeriodForms.Germs

@[expose] public section

/-!
# Rational sections on principal open sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Filter

open scoped Topology

/-- A section in ambient coordinates has a common real denominator on each chart. -/
structure Charts (k n m : ℕ) where
  count : ℕ
  den : Fin count → RealSpace k → ℝ
  num : Fin count → RealSpace k → Form n m ℂ

namespace Charts

variable {a k n m : ℕ} (A : Charts k n m)

def localForm (i : Fin A.count) (x : RealSpace k) : Form n m ℂ :=
  (A.den i x)⁻¹ • A.num i x

def sq (x : RealSpace k) : ℝ := ∑ i, A.den i x ^ 2

def blended (x : RealSpace k) : Form n m ℂ :=
  (A.sq x)⁻¹ • ∑ i, A.den i x • A.num i x

def patch (i : Fin A.count) : Set (RealSpace k) := {x | A.den i x ≠ 0}

def Covers (S : Set (RealSpace k)) : Prop := ∀ x ∈ S, ∃ i, x ∈ A.patch i

structure Smooth : Prop where
  den : ∀ i, ContDiff ℝ 1 (A.den i)
  num : ∀ i, ContDiff ℝ 1 (A.num i)

theorem sq_pos {i : Fin A.count} {x : RealSpace k} (h : x ∈ A.patch i) :
    0 < A.sq x :=
  Finset.sum_pos' (fun j _ => sq_nonneg (A.den j x))
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero h⟩

theorem smooth_local (h : A.Smooth) {i : Fin A.count} {x : RealSpace k}
    (hx : x ∈ A.patch i) : ContDiffAt ℝ 1 (A.localForm i) x :=
  ((h.den i).contDiffAt.inv hx).smul (h.num i).contDiffAt

theorem smooth_blended (h : A.Smooth) {S : Set (RealSpace k)} (hc : A.Covers S)
    {x : RealSpace k} (hx : x ∈ S) : ContDiffAt ℝ 1 A.blended x := by
  obtain ⟨i,hi⟩ := hc _ hx
  have hq : ContDiff ℝ 1 A.sq := ContDiff.sum (fun j _ => (h.den j).pow 2)
  have hp : ContDiff ℝ 1 (fun y => ∑ j, A.den j y • A.num j y) :=
    ContDiff.sum (fun j _ => (h.den j).smul (h.num j))
  exact (hq.contDiffAt.inv (A.sq_pos hi).ne').smul hp.contDiffAt

theorem open_patch (h : A.Smooth) (i : Fin A.count) : IsOpen (A.patch i) :=
  isOpen_ne_fun (h.den i).continuous continuous_const

def fiber (B : Charts (a+m) n m) (t : RealSpace a) : Charts m n m :=
  ⟨B.count,fun i y => B.den i (Fin.append t y),fun i y => B.num i (Fin.append t y)⟩

theorem fiber_blended (B : Charts (a+m) n m) (t : RealSpace a) :
    (B.fiber t).blended = fun y => B.blended (Fin.append t y) := rfl

end Charts

end SharpPeriods.Forms
