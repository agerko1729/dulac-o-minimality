module

public import SharpLN.ExpRemoval
public import SharpLN.ExpRows
public import SharpLN.SourceReduction

/-!
# Box counts with polynomial signs and arbitrary exponential equations

The exponents may be any of the given real polynomial outputs
of a complex chain. Pad their number in advance and sum
squared residuals for all indicated equations.
-/

@[expose] public section

set_option autoImplicit false

namespace SharpLN.Presentation

noncomputable section

open LN Set Annular Annular.Rectangle FiberDescent Morse

def boxExponent (E : ℕ → ℕ) (B : ℕ) := (B+3)*Rectangle.power E B (2*B)+1

theorem boxExponent_primrec {E : ℕ → ℕ} (he : Primrec E) : Primrec (boxExponent E) :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp .id (.const 3))
    ((Rectangle.power_primrec he).comp .id (Primrec.nat_mul.comp (.const 2) .id)))

private theorem absorb (D B : ℕ) : 2*D^2*B + 2*B + 2*B + 2*B + 2 ≤ (D+2)^(B+3) := by
  have h : ∀ k : ℕ, 2*k + 2 ≤ (D+2)^(k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (show 2*(k+1)+2 ≤ (2*k+2)*2 by omega).trans (Nat.mul_le_mul ih (by omega))
  calc
    _ ≤ (2*B+2)*(D+2)^2 := by nlinarith [Nat.zero_le (D*B)]
    _ ≤ (D+2)^(B+1) * (D+2)^2 := Nat.mul_le_mul_right _ (h B)
    _ = _ := by rw [← pow_add]

theorem exponential_boxes {E : ℕ → ℕ} (h : ProductEstimate E) : BoxBound true (boxExponent E) := by
  intro B q D T v hq hv S J hs _
  have hreg := regular_bound h (2*B) B (2*D^2*B + 2*B + 2*B + 2*B)
  refine (rows_sign v J hq hv hs hreg).trans (Nat.cast_le.mpr ?_)
  rw [boxExponent, pow_succ (D+2), pow_mul, mul_comm (D+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (absorb D B) _) (by omega)

/-- The component hypothesis in the compact margin criterion.
Only the ordinary complex regular-count estimate is used. -/
theorem margin_sources_of_ordinary {E₀ : ℕ → ℕ} (hp : Primrec E₀) (h : OrdinaryEstimate E₀) :
    ∃ P, Primrec P ∧ Monotone P ∧ SourceEstimate MarginBlocks P := by
  obtain ⟨E, he, hE⟩ := product_of_ordinary hp h
  let K := panelExponent (Charts.countBound E₀) (boxExponent E)
  have hk : Primrec K := panelExponent_primrec (Charts.countBound_primrec hp) (boxExponent_primrec he)
  have hs : SourceEstimate MarginBlocks K :=
    mixed_sources_of_boxes (Charts.counts_of_ordinary (h 1)) (exponential_boxes hE)
  refine ⟨AnnularRecursion.runningMax K, AnnularRecursion.runningMax_primrec hk,
    monotone_nat_of_le_succ (fun _ => le_max_right _ _), ?_⟩
  intro n X F D hX
  refine (hs n X F D hX).trans (Nat.cast_le.mpr ?_)
  exact Nat.pow_le_pow_right (by omega) (AnnularRecursion.le_runningMax K le_rfl)

end

end SharpLN.Presentation
