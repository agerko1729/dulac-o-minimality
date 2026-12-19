module

public import PeriodForms.Selected
public import PeriodElementary.Periods
public import PeriodWitness.Theorem

@[expose] public section

/-!
# Elementary format for an arbitrary set of valid slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles Set Triangulating Transport Volumes Counts

attribute [local irreducible] upper periodFormat

variable {a b m N r : ℕ}

theorem Selected.price {Z : Branch b a m N r} (A : Selected Z.pairing N)
    (hA : ∀ y ∈ Z.domain, suffix y ∈ A.used) : Z.Price (upper 498 N) := by
  obtain ⟨s,hs,h⟩ := Elementary.guarded_models A.size A.locus A.boundary A.guard
  let Y := Elementary.withSlots Z s hs
  have h' : ∀ y ∈ Y.domain, ∃ W, Y.covers y W ∧ ∃ Q : Shape Y.pairing W (upper 200 N), Q.Evaluated A.used := by
    intro y hy
    let W := region s (signature s (suffix y))
    obtain ⟨hW,T,hv,_,R,hR⟩ := h _ (A.included (hA y hy)) (A.closed _ (hA y hy))
    refine ⟨W,?_,_,A.evaluation hW (ascend 200 N) T hv R hR⟩
    intro z hz
    apply signature_eq.mpr
    exact fun p hp => (hz.2.2 p hp).1.symm
  have hz := Forms.price (Z := Y) A.used hA h' Witness.integrals_verified
  change Z.Price (chainCost (upper 252) (faceSize (upper 200 N))) at hz
  exact Elementary.price_enlarge hz (Elementary.bound N)

def Localized : DataClass :=
  fun {_ _ _ N _} Z => ∃ A : Selected Z.pairing N, ∀ y ∈ Z.domain, suffix y ∈ A.used

theorem localized {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K) (hk : ∀ n, upper 498 n ≤ K n) :
    Conclusion Localized K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ ⟨A,hA⟩ => Elementary.price_enlarge (A.price hA) (hk N))
  exact (show N+1 ≤ 2^20+N by omega).trans ((Counts.initial 498 N).trans (hk N))

theorem localized_periods : Conclusion Localized periodFormat :=
  localized periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 498 ≤ 2^20+n))

end SharpPeriods.Forms
