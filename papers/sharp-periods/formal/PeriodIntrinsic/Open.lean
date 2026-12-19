module

public import PeriodIntrinsic.Extensions
public import PeriodIntrinsic.Represent

@[expose] public section

/-!
# Relative openness and the absolute case
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Intrinsic

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Filter Forms Stokes

open scoped Topology

variable {a m n : ℕ} {t : RealSpace a} {S : Set (RealSpace m)}

def RelativelyOpen (V S : Set (RealSpace m)) := ∀ x ∈ S, x ∈ V → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ V

theorem Chart.extends_of_open (A : Chart a n m) (ho : RelativelyOpen (A.patch t) S)
    (hr : RegularOn (S ∩ A.patch t) (A.surface t)) {x : RealSpace m} (hx : x ∈ S) (hi : x ∈ A.patch t) :
    Nonempty (A.Extension t S x) := by
  obtain ⟨g,hg,he⟩ := hr x ⟨hx,hi⟩
  refine ⟨⟨g,hg,?_⟩⟩
  filter_upwards [ho _ hx hi,he] with y hy he'
  exact fun h => ⟨hy h,he' ⟨h,hy h⟩⟩

theorem Chart.regular_surface (A : Chart a n m) (h : RegularOn A.source A.map) :
    RegularOn (S ∩ A.patch t) (A.surface t) := by
  have hc : RegularOn (S ∩ A.patch t) (fun _ : RealSpace m => t) :=
    RegularOn.of_diff (fun _ _ => contDiffAt_const)
  exact h.comp (hc.append (RegularOn.of_diff (fun _ _ => contDiffAt_id))) (fun _ hx => hx.2)

namespace Atlas

variable (A : Atlas a n m)

theorem regular_of_open (hc : ∀ x ∈ S, ∃ i, x ∈ (A.chart i).patch t)
    (ho : ∀ i, RelativelyOpen ((A.chart i).patch t) S)
    (hr : ∀ i, RegularOn (S ∩ (A.chart i).patch t) ((A.chart i).surface t))
    (hg : ∀ k (f : Test S k) i j, f.atPoint ∈ (A.chart i).patch t → f.atPoint ∈ (A.chart j).patch t →
      (A.chart i).value t f = (A.chart j).value t f) : A.Regular t S :=
  ⟨hc,fun i _ hx hi => (A.chart i).extends_of_open (ho i) (hr i) hx hi,hg⟩

def none (a n m : ℕ) : Atlas a n m := ⟨0,Fin.elim0⟩

theorem absolute (B : Atlas a n.pred m) (hr : A.Regular t S) (hc : A.Closed t S) :
    A.Relative B t S ∅ := by
  have h : B.Regular t ∅ :=
    ⟨fun _ hx => hx.elim,fun _ _ hx => hx.elim,fun _ f => f.mem.elim⟩
  exact ⟨hr,fun _ => h,hc,fun _ _ f => f.mem.elim,fun _ _ f => f.mem.elim⟩

end Atlas

end SharpPeriods.Intrinsic
