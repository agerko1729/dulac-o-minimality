module

public import SharpLN.FamilyGaps

@[expose] public section

/-!
# Coordinates of the augmented projections (§7.3)

The slicing proof uses dimensions written with an added
block on the left. This lemma identifies the coordinates
explicitly and applies to expressions for the same
dimensions in arbitrary order.
-/

namespace SharpLN.Presentation

open LN Set MeasureTheory

set_option autoImplicit false

noncomputable section

variable {n k m a b F D d : ℕ} {R : Blocks} {E : ℕ → ℕ}

def extra (n : ℕ) (j : Fin k) (ha : a = k+n) (i : Fin b) : Fin a :=
  if h : i.val < n then ⟨i.val,by omega⟩ else ⟨n+j.val,by omega⟩

theorem withCoord_eq (j : Fin k) (n : ℕ) :
    withCoord j n = (fun z : RealSpace (k+n) => z ∘ (extra n j rfl : Fin (1+n) → Fin (k+n))) := by
  induction n with
  | zero =>
    funext z i
    simp [withCoord,extra]
  | succ n ih =>
    funext z
    refine funext (Fin.cases ?_ (fun i => ?_))
    · rfl
    · change withCoord j n (Fin.tail z) i = z (extra (n+1) j rfl i.succ)
      rw [ih]
      change z (extra n j rfl i).succ = _
      apply congrArg z
      apply Fin.ext
      by_cases hi : i.val < n
      · simp [extra,hi]
      · simp [extra,hi]; omega

theorem SourceEstimate.gap_projections (h : SourceEstimate R E) {K : Compact a}
    {f : RealSpace a → ℝ} (hs : K ∈ family (sources R) a F D) (hf : LevelCosts f d)
    (ha : a = k+n) (hb : b = 1+n) (hn : n ≤ a)
    (hz : ∀ j : Fin k, volume ((fun z : RealSpace a => z ∘ (extra n j ha : Fin b → Fin a)) ''
      patch K f) = 0) :
    volume ((fun z : RealSpace a => z ∘ Fin.castLE hn) ''
      (patchGap K f hf.continuous : Set (RealSpace a))) = 0 := by
  subst a
  subst b
  apply h.family_gap_null hs hf
  intro j
  rw [withCoord_eq]
  exact hz j

end

end SharpLN.Presentation
