module

public import PeriodForms.Input

@[expose] public section

/-!
# Sharpness for closed absolute and relative forms in rational charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Forms

open scoped BigOperators

open SharpLN.LN SharpPeriods.Boxes SharpPeriods.Cycles SharpPeriods.Stokes Set Triangulating Transport Chains Volumes Counts

variable {a b m N r : ℕ}

theorem step (j k N : ℕ) : upper j (upper k N) ≤ upper (k+1+j) N := by
  have h : Height.Within (2^20+N) (k+1) (2^20+upper k N) := by
    simpa only [zero_max] using
      (show Height.Within (2^20+N) 0 (2^20) from Nat.le_add_right ..).add
        (show Height.Within (2^20+N) k (upper k N) from le_rfl)
  rw [Nat.add_comm (k+1) j]
  exact Counts.combine h (show Height.Within (2^20+upper k N) j (upper j (upper k N)) from le_rfl)

attribute [local irreducible] upper periodFormat

def Rational (q : ℕ) : DataClass :=
  fun {_ a _ N _} Z => ∃ A : RationalFamily a Z.Space (upper q N),
    Z.pairing = A.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ A.used

theorem rational_price {q : ℕ} {Z : Branch b a m N r} (h : Rational q Z) :
    Z.Price (upper (q+507) N) := by
  obtain ⟨A,he,hA⟩ := h
  let Y := Z.resize ((ascend q N).trans (ascend 7 (upper q N)))
  have hl : Localized Y := by
    change ∃ D : Selected Z.pairing (upper 7 (upper q N)), ∀ y ∈ Z.domain, suffix y ∈ D.used
    rw [he]
    exact ⟨A.selected,hA⟩
  obtain ⟨D,hD⟩ := hl
  have hd := D.price hD
  change Z.Price (upper 498 (upper 7 (upper q N))) at hd
  exact Elementary.price_enlarge hd ((step 498 7 _).trans (step 506 q N))

theorem rational {q : ℕ} {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, upper (q+507) n ≤ K n) : Conclusion (Rational q) K := by
  refine conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ h => Elementary.price_enlarge (rational_price h) (hk N))
  exact (show N+1 ≤ 2^20+N by omega).trans ((Counts.initial (q+507) N).trans (hk N))

def Claims : Prop :=
  Conclusion Localized periodFormat ∧
  ∀ q, Conclusion (Rational q) (upper (q+507)) ∧ (q+507 ≤ 2^20 → Conclusion (Rational q) periodFormat)

theorem verified : Claims :=
  ⟨localized_periods,fun _ =>
    ⟨rational (upper_pr _) (upper_mono _) (fun _ => le_rfl),fun h =>
      rational periodFormat_primrec periodFormat_mono (fun _ => Counts.budget (h.trans (Nat.le_add_right ..)))⟩⟩

end SharpPeriods.Forms
