module

public import PeriodIntrinsic.Quotients

@[expose] public section

/-!
# Syntax of direct and separate chart graphs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Counts

open Volumes hiding Fits
open Cycles.Size (Fits height)

variable {a n m N j k l : ℕ}

/-- A list of rational expressions or a sign formula describing the
graph on Q. In the second case the formula may choose arbitrary
answers off Q. -/
inductive MapDescription (N : ℕ) (Q : Set (RealSpace k)) (f : RealSpace k → RealSpace l) : Prop
  | graph (S : Set (RealSpace (k+l))) (h : TemplateBound S N)
      (he : ∀ x ∈ Q, ∀ y, Fin.append x y ∈ S ↔ y = f x)
  | ratios (p q : Fin l → PolynomialTree k)
      (hp : ∀ i, Forms.Small (p i) N) (hq : ∀ i, Forms.Small (q i) N)
      (he : ∀ x ∈ Q, ∀ i, Forms.evaluate (q i) x ≠ 0 ∧ f x i = Forms.evaluate (p i) x / Forms.evaluate (q i) x)

theorem MapDescription.describes {Q : Set (RealSpace k)} {f : RealSpace k → RealSpace l}
    (h : MapDescription N Q f) : Describes N 3 Q f := by
  cases h with
  | graph S h he => exact ⟨S,(Forms.signs_tree h).mono (up (by decide : 2 ≤ 3)),he⟩
  | ratios p q hp hq he => exact Describes.trees p q hp hq he

structure ListChart.Trees (A : ListChart a n m) (N : ℕ) : Prop where
  coordinates : A.coordinates ≤ N
  terms : A.terms ≤ N
  source : TemplateBound A.source N
  coord : MapDescription N A.source A.coord
  coeff : MapDescription N (mapGraph A.source A.coord) A.coeff

theorem ListChart.Trees.described {A : ListChart a n m} (h : A.Trees N) : A.Described N 3 :=
  ⟨(Size.Fits.start h.coordinates).widen (by decide),(Size.Fits.start h.terms).widen (by decide),
    (Forms.signs_tree h.source).mono (up (by decide : 2 ≤ 3)),h.coord.describes,h.coeff.describes⟩

inductive Atlas.Syntax (N : ℕ) : Atlas a n m → Prop
  | full {A : Atlas a n m} (h : A.Trees N) : Syntax N A
  | list {c : ℕ} (v : Fin c → ListChart a n m) (hc : c ≤ N) (h : ∀ i, (v i).Trees N) :
      Syntax N (ListChart.atlas v)

theorem Atlas.Syntax.bounded {A : Atlas a n m} (h : Atlas.Syntax N A) : A.Bounded N 5 := by
  cases h with
  | full h => exact h.bounded.widen (by decide)
  | list v hc h =>
    exact ListChart.bounded ((Size.Fits.start hc).widen (by decide : 0 ≤ 3))
      (fun i => (h i).described)

end SharpPeriods.Intrinsic
