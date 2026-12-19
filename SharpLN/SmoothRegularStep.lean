module

public import SharpLN.HigherFibers
public import SharpLN.RegionBarrier
public import SharpLN.SmoothPatch
public import SharpLN.SmoothColorPartition

@[expose] public section

/-!
# The clipped induction step

A regular piece admits a single polynomial barrier
that is positive in the piece and zero at every
new limit point. The induction step bounds fibers
on these pieces using a bound for smaller pieces.
-/

namespace SharpLN.SmoothSA

open Set Function FiberDescent Ordinary

noncomputable section

set_option autoImplicit false

def BudgetInduction (m q k : ℕ) (b η : ℝ) (P V : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ k → ∀ D' ≤ P, ∀ N',
    Sample (factored m q) (k-j) (FlagRecursion.angle k j b) η D' N' → N' ≤ V

def BarrierCover (a : ℕ → ℕ) : Prop :=
  ∀ (m D : ℕ) (S : Set (Space m)), SignBudget id S D →
    ∃ n ≤ (D+2)^a m, ∃ c : Fin n → Patch m ((D+2)^a m),
      S = ⋃ i, (c i).source ∧ ∀ i, Barrier ((D+2)^a m) (c i).source

def RegularStep (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ m q k b η D (p : Piece m k) (P : Patch m D),
    2 ≤ k → k ≤ q → 0 < b → b ≤ 1 → η ≤ FlagRecursion.threshold k b →
    Presentation q b η D p → p.source = P.sourceE → P.r+k=m → Barrier D P.source → p.source.Nonempty →
    ∀ V, BudgetInduction m q k b η ((D+2)^a m q) V →
      ∀ y, (p.map ⁻¹' {y}).encard ≤ (↑((D+2)^a m q * V) : ℕ∞)

def regularExponent (a : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (m q : ℕ) := a m + (a m+3)*e m q

theorem regularExponent_primrec {a : ℕ → ℕ} {e : ℕ → ℕ → ℕ} (ha : Primrec a) (he : Primrec₂ e) :
    Primrec₂ (regularExponent a e) :=
  Primrec.nat_add.comp₂ (ha.comp₂ .left)
    (Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ (ha.comp₂ .left) (.const 3)) he)

theorem regularExponent_bound (a : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (m q D : ℕ) :
    (D+2)^a m * ((D+2)^(a m+1)+2)^e m q ≤ (D+2)^regularExponent a e m q := by
  unfold regularExponent
  rw [pow_add (D+2) (a m) ((a m+3)*e m q)]
  exact Nat.mul_le_mul_left _ (price_comp D (a m+1) _)

end
end SharpLN.SmoothSA
